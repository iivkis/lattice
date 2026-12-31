//! `#[export]` tables and safe C trampolines for binds (SPEC §11.1, §7.2).
//!
//! An exported function gets a C-ABI symbol and a signature derived from its LIR
//! types. A bind that returns a buffer gets a trampoline that owns the out-buffer
//! lifetime, so the C side never sees a LATTICE linear value.

use crate::erase::{definitely_erased_type, stored_lir_ty, EraseOptions};
use crate::layout::{Layout, LayoutEnv, Repr};
use crate::lir::{multi_return_layout, LirFn, LirTy};
use lattice_ast::core::FloatTy;
use std::collections::{BTreeMap, BTreeSet};

/// A field in the C representation of an exported aggregate.
///
/// LIR deliberately keeps aggregates as memory objects.  The export table is
/// the place where the source-level field names and C11 offsets are retained,
/// so the LLVM backend and the generated header describe the same object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CField {
    pub name: String,
    pub offset: u32,
    pub ty: LirTy,
}

impl CField {
    fn c_declaration(&self) -> String {
        fn declarator(ty: &LirTy, name: &str) -> String {
            if let LirTy::Arr { elem, len } = ty {
                return declarator(elem, &format!("{name}[{len}]"));
            }
            format!("{} {};", ty.c_name(), name)
        }
        format!("  {}\n", declarator(&self.ty, &self.name))
    }
}

/// A C11 struct layout needed by an export signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CStruct {
    pub name: String,
    pub size: u32,
    pub align: u32,
    pub fields: Vec<CField>,
}

impl CStruct {
    pub fn c_declaration(&self) -> String {
        let mut out = format!("typedef struct {} {{\n", self.name);
        for field in &self.fields {
            out.push_str(&field.c_declaration());
        }
        out.push_str(&format!("}} {};\n", self.name));
        out
    }
}

fn c_structs(layout: &LayoutEnv) -> BTreeMap<String, CStruct> {
    let mut out = BTreeMap::new();
    for (name, (repr, fields)) in &layout.structs {
        // A qualified layout key has no C spelling (`typedef struct
        // inner::Mem` is not C); module `repr(C)` types keep their layout
        // for erasure and execution but get no C declaration (D-119).
        if *repr != Repr::C || name.contains("::") {
            continue;
        }
        let mut c_fields = Vec::new();
        let mut offset = 0u32;
        let mut align = 1u32;
        let mut valid = true;
        for (index, field_ty) in fields.iter().enumerate() {
            let field_name = layout
                .field_names
                .get(name)
                .and_then(|names| names.get(index))
                .cloned()
                .unwrap_or_else(|| format!("f{index}"));
            if definitely_erased_type(field_ty) {
                continue;
            }
            let Some(ty) = stored_lir_ty(field_ty, layout) else {
                valid = false;
                break;
            };
            let (Some(size), Some(field_align)) = (ty.size(), ty.align()) else {
                valid = false;
                break;
            };
            offset = Layout::round_up(offset, field_align);
            c_fields.push(CField {
                name: field_name.clone(),
                offset,
                ty,
            });
            offset = match offset.checked_add(size) {
                Some(value) => value,
                None => {
                    valid = false;
                    break;
                }
            };
            align = align.max(field_align);
        }
        if !valid || c_fields.is_empty() {
            continue;
        }
        out.insert(
            name.clone(),
            CStruct {
                name: name.clone(),
                size: Layout::round_up(offset, align),
                align,
                fields: c_fields,
            },
        );
    }
    out
}

/// One exported symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportEntry {
    /// The LATTICE function name.
    pub name: String,
    /// The C symbol emitted for it.
    pub symbol: String,
    pub params: Vec<LirTy>,
    pub rets: Vec<LirTy>,
    /// Content address of the erased function this entry calls.
    pub hash: String,
}

/// Name of the caller-owned result structure for a multi-value export.
pub fn result_struct_name(symbol: &str) -> String {
    format!("{}_result", symbol)
}

/// C layout of the result structure used by a multi-value export.  The
/// structure is deliberately derived from the same erased types as the LIR
/// function, rather than from a source-level tuple spelling.
pub fn result_struct(symbol: &str, rets: &[LirTy]) -> Option<CStruct> {
    // Erased fields and 16-bit floats have no portable C11 result-field
    // spelling in this ABI.  Arrays, on the other hand, have an explicit C
    // array declarator and use the same byte layout as `llvm_c_ty`.
    fn unsupported_field(ty: &LirTy) -> bool {
        match ty {
            LirTy::Unit | LirTy::Erased => true,
            LirTy::Float { kind } => matches!(kind, FloatTy::F16 | FloatTy::BF16),
            LirTy::Arr { elem, .. } | LirTy::Ptr { to: elem, .. } => unsupported_field(elem),
            _ => false,
        }
    }
    if rets.iter().any(unsupported_field) {
        return None;
    }
    let (size, slots) = multi_return_layout(rets)?;
    let align = rets
        .iter()
        .map(|ty| ty.align())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()
        .unwrap_or(1);
    Some(CStruct {
        name: result_struct_name(symbol),
        size,
        align,
        fields: slots
            .into_iter()
            .enumerate()
            .map(|(index, (offset, ty))| CField {
                name: format!("ret{index}"),
                offset,
                ty,
            })
            .collect(),
    })
}

impl ExportEntry {
    /// The C prototype, e.g. `uint32_t lat_uart_tx_byte(uint8_t tx)`.
    ///
    /// A multi-value export returns `void` and takes a trailing pointer to the
    /// generated `*_result` structure.  The caller owns that storage; the
    /// callee writes every return field before returning.  This is the C ABI
    /// counterpart of the internal caller-owned multi-return convention.
    pub fn prototype(&self) -> Option<String> {
        let (ret, result_param) = match self.rets.as_slice() {
            [] => ("void".to_string(), None),
            [ret] => (ret.c_name(), None),
            _ => {
                result_struct(&self.symbol, &self.rets)?;
                (
                    "void".to_string(),
                    Some(format!("{} *out", result_struct_name(&self.symbol))),
                )
            }
        };
        let mut params: Vec<String> = self
            .params
            .iter()
            .enumerate()
            .map(|(i, t)| format!("{} a{i}", t.c_name()))
            .collect();
        if let Some(param) = result_param {
            params.push(param);
        }
        let params = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        Some(format!("{ret} {}({params})", self.symbol))
    }
}

/// A safe C-ABI wrapper for a bind with a buffer return (§7.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trampoline {
    pub bind_symbol: String,
    pub wrapper_symbol: String,
    /// Byte capacity the wrapper offers to the C side.
    pub buffer_bytes: u32,
    pub prototype: String,
}

impl Trampoline {
    /// The generated C wrapper. It owns the buffer, so the caller can never
    /// observe an unwritten linear value.
    pub fn c_source(&self) -> String {
        format!(
            "/* lat trampoline for {bind} */\n\
             {prototype} {{\n\
             \x20 uint8_t lat_buf[{cap}];\n\
             \x20 return {bind}(lat_buf, sizeof lat_buf);\n\
             }}\n",
            bind = self.bind_symbol,
            prototype = self.prototype,
            cap = self.buffer_bytes,
        )
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExportTable {
    pub entries: Vec<ExportEntry>,
    pub trampolines: Vec<Trampoline>,
    /// C layouts referenced by exported parameters and results.  Keeping these
    /// beside the entries prevents a header from naming an undeclared type.
    pub structs: BTreeMap<String, CStruct>,
}

impl ExportTable {
    pub fn find(&self, symbol: &str) -> Option<&ExportEntry> {
        self.entries.iter().find(|e| e.symbol == symbol)
    }

    /// Build the table for the functions the manifest marks `#[export]`.
    pub fn build(functions: &[LirFn], opts: &EraseOptions) -> ExportTable {
        let mut entries = Vec::new();
        for f in functions {
            if !opts.exports.contains(&f.name) {
                continue;
            }
            entries.push(ExportEntry {
                name: f.name.clone(),
                symbol: opts
                    .export_symbols
                    .get(&f.name)
                    .cloned()
                    .unwrap_or_else(|| c_symbol(&f.name)),
                params: f.params.iter().map(|(_, t)| t.clone()).collect(),
                rets: f.rets.clone(),
                hash: f.hash.hex.clone(),
            });
        }
        entries.sort_by(|a, b| a.symbol.cmp(&b.symbol));
        ExportTable {
            entries,
            trampolines: Vec::new(),
            structs: c_structs(&opts.layout),
        }
    }

    /// Add a trampoline for a bind that writes through an out-buffer.
    pub fn add_trampoline(&mut self, bind_symbol: &str, buffer_bytes: u32, ret: LirTy) {
        let wrapper = format!("lat_{bind_symbol}_safe");
        let prototype = format!(
            "{} {}(void* out_buf, uint64_t out_len)",
            ret.c_name(),
            wrapper
        );
        self.trampolines.push(Trampoline {
            bind_symbol: bind_symbol.to_string(),
            wrapper_symbol: wrapper,
            buffer_bytes,
            prototype,
        });
    }

    /// All C symbols declared by the table, for the generated header.
    pub fn header(&self) -> String {
        let mut s = String::from(
            "/* generated by lat: export table */\n#include <stdint.h>\n#include <stdbool.h>\n\n",
        );
        for c in self.structs.values() {
            s.push_str(&c.c_declaration());
            s.push('\n');
        }
        let mut result_structs = BTreeSet::new();
        for e in &self.entries {
            if e.rets.len() > 1 {
                if let Some(result) = result_struct(&e.symbol, &e.rets) {
                    if result_structs.insert(result.name.clone()) {
                        s.push_str(&result.c_declaration());
                        s.push('\n');
                    }
                }
            }
            if let Some(prototype) = e.prototype() {
                s.push_str(&format!("{prototype};\n"));
            } else {
                // Do not emit a fabricated declaration for an invalid export.
                // `validate_program` rejects the program before this header is
                // used by the normal build pipeline.
                s.push_str(&format!(
                    "/* rejected export {} with an unsupported result layout */\n",
                    e.symbol
                ));
            }
        }
        for t in &self.trampolines {
            s.push_str(&t.c_source());
        }
        s
    }

    /// The symbols that must be unique across a program.
    pub fn symbols(&self) -> BTreeSet<String> {
        self.entries.iter().map(|e| e.symbol.clone()).collect()
    }
}

/// A C-safe symbol name for a LATTICE function.
pub fn c_symbol(name: &str) -> String {
    let mut out = String::from("lat_");
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lir::LirFn;
    use lattice_ast::Hash;

    fn lir(name: &str) -> LirFn {
        LirFn {
            name: name.into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![(0, LirTy::int(8, false))],
            rets: vec![LirTy::int(32, false)],
            entry: 0,
            regions: Vec::new(),
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        }
    }

    #[test]
    fn only_declared_exports_are_emitted() {
        let mut opts = EraseOptions::default();
        opts.exports.insert("uart_tx_byte".into());
        let table = ExportTable::build(&[lir("uart_tx_byte"), lir("helper")], &opts);
        assert_eq!(table.entries.len(), 1);
        assert_eq!(table.entries[0].symbol, "lat_uart_tx_byte");
    }

    #[test]
    fn an_explicit_export_symbol_is_preserved() {
        let mut opts = EraseOptions::default();
        opts.exports.insert("uart_tx_byte".into());
        opts.export_symbols
            .insert("uart_tx_byte".into(), "uart_tx".into());
        let table = ExportTable::build(&[lir("uart_tx_byte")], &opts);
        assert_eq!(table.entries[0].symbol, "uart_tx");
        assert!(table.header().contains("uint32_t uart_tx(uint8_t a0);"));
    }

    #[test]
    fn prototypes_use_c_names() {
        let e = ExportEntry {
            name: "f".into(),
            symbol: "lat_f".into(),
            params: vec![LirTy::int(8, false)],
            rets: vec![LirTy::int(32, false)],
            hash: "00".into(),
        };
        assert_eq!(e.prototype().as_deref(), Some("uint32_t lat_f(uint8_t a0)"));
    }

    #[test]
    fn multi_value_exports_use_caller_owned_result_storage() {
        let e = ExportEntry {
            name: "pair".into(),
            symbol: "lat_pair".into(),
            params: vec![LirTy::int(8, false)],
            rets: vec![LirTy::int(64, false), LirTy::int(32, true)],
            hash: "00".into(),
        };
        assert_eq!(
            e.prototype().as_deref(),
            Some("void lat_pair(uint8_t a0, lat_pair_result *out)")
        );
        let mut table = ExportTable::default();
        table.entries.push(e);
        let header = table.header();
        assert!(header.contains("typedef struct lat_pair_result"));
        assert!(header.contains("uint64_t ret0;"));
        assert!(header.contains("int32_t ret1;"));
        assert!(header.contains("void lat_pair(uint8_t a0, lat_pair_result *out);"));
        assert!(!header.contains("rejected export"));
    }

    #[test]
    fn array_result_fields_use_c_array_declarators() {
        let e = ExportEntry {
            name: "array_pair".into(),
            symbol: "array_pair".into(),
            params: vec![LirTy::int(8, false)],
            rets: vec![
                LirTy::Arr {
                    elem: Box::new(LirTy::int(8, false)),
                    len: 3,
                },
                LirTy::int(64, false),
            ],
            hash: "00".into(),
        };
        let mut table = ExportTable::default();
        table.entries.push(e);
        let header = table.header();
        assert!(header.contains("uint8_t ret0[3];"), "{header}");
        assert!(header.contains("uint64_t ret1;"), "{header}");
        assert!(
            header.contains("void array_pair(uint8_t a0, array_pair_result *out);"),
            "{header}"
        );
    }

    #[test]
    fn trampolines_own_the_buffer() {
        let mut t = ExportTable::default();
        t.add_trampoline("sqlite3_step", 64, LirTy::int(32, true));
        let src = t.trampolines[0].c_source();
        assert!(src.contains("uint8_t lat_buf[64]"));
        assert!(src.contains("lat_sqlite3_step_safe"));
    }

    #[test]
    fn symbol_mangling_is_total() {
        assert_eq!(c_symbol("a::b"), "lat_a__b");
        assert_eq!(c_symbol("ok_1"), "lat_ok_1");
    }
}
