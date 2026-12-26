//! Compiler-generated type schemas for derived traversals (SPEC §12.2).
//!
//! A schema is deliberately data, not executable code.  The expander builds it
//! from the typed surface declarations; the VM and the hosted runtime consume
//! the same bounded, length-prefixed representation.  References are indices
//! into `DeriveSchema::types`, which also makes recursive declarations
//! representable without inlining them forever.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveSchema {
    pub types: Vec<DeriveType>,
    pub root: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeriveType {
    Unit,
    Bool,
    Char,
    Int {
        bits: u8,
        signed: bool,
    },
    Float {
        bits: u8,
    },
    Str,
    String,
    Bytes,
    Vec(u32),
    Array {
        elem: u32,
        len: u64,
    },
    Tuple(Vec<u32>),
    Option(u32),
    Result(u32, u32),
    Secret(u32),
    Struct(DeriveStruct),
    Enum(DeriveEnum),
    /// A type parameter which has not been closed by monomorphisation.  It is
    /// retained so diagnostics can name it; execution rejects it rather than
    /// assigning it a fabricated layout.
    Generic(String),
    /// An ownership/borrow wrapper. The payload schema is shared with the
    /// wrapped type; the wrapper itself does not add a runtime field.
    Ref(u32),
    /// An opaque/manual type.  Its representation is not guessed by derive.
    Opaque(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveStruct {
    pub name: String,
    pub fields: Vec<DeriveField>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveEnum {
    pub name: String,
    pub variants: Vec<DeriveVariant>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveVariant {
    /// Declared (runtime/pattern) variant name.
    pub name: String,
    /// Name used by the serialization format.  It may differ under `ser(rename)`
    /// or `rename_all`; keeping both avoids confusing a wire tag with the value's
    /// actual enum tag.
    pub wire: String,
    pub named: bool,
    /// SER_SKIP, SER_DEFAULT, SER_TRANSPARENT (field flags use the same bits).
    pub flags: u8,
    pub fields: Vec<DeriveField>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveField {
    pub name: String,
    pub wire: String,
    pub ty: u32,
    /// SER_SKIP, SER_DEFAULT, SER_TRANSPARENT, DBG_SKIP, DBG_REDACTED.
    pub flags: u8,
}

pub const SER_SKIP: u8 = 1;
pub const SER_DEFAULT: u8 = 2;
pub const SER_TRANSPARENT: u8 = 4;
pub const DBG_SKIP: u8 = 8;
pub const DBG_REDACTED: u8 = 16;
/// Marks the single unit variant selected by `derive(Default)`.
pub const DEFAULT_VARIANT: u8 = 32;

impl DeriveSchema {
    pub fn new(types: Vec<DeriveType>, root: u32) -> Self {
        Self { types, root }
    }

    pub fn root(&self) -> Option<&DeriveType> {
        self.types.get(self.root as usize)
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_u32(&mut out, self.types.len() as u32);
        for ty in &self.types {
            encode_type(&mut out, ty);
        }
        put_u32(&mut out, self.root);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let mut c = Cursor::new(bytes);
        let count = c.u32()? as usize;
        if count > 1_000_000 {
            return Err("derive schema has too many types".into());
        }
        let mut types = Vec::with_capacity(count.min(4096));
        for _ in 0..count {
            types.push(decode_type(&mut c)?);
        }
        let root = c.u32()?;
        if root as usize >= types.len() || c.remaining() != 0 {
            return Err("invalid derive schema root or trailing bytes".into());
        }
        // Check every reference before exposing the schema to a backend.
        for ty in &types {
            validate_refs(ty, types.len())?;
        }
        Ok(Self { types, root })
    }

    pub fn operation(&self, operation: &str) -> String {
        format!("{operation}:{}", hex_encode(&self.encode()))
    }

    pub fn parse_operation(text: &str) -> Result<(String, DeriveSchema), String> {
        let (operation, hex) = text
            .split_once(':')
            .ok_or_else(|| "derive operation has no schema separator".to_string())?;
        if operation.is_empty()
            || !operation
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        {
            return Err("invalid derive operation name".into());
        }
        let bytes = hex_decode(hex)?;
        Ok((operation.to_string(), Self::decode(&bytes)?))
    }
}

fn validate_refs(ty: &DeriveType, count: usize) -> Result<(), String> {
    let mut refs = Vec::new();
    match ty {
        DeriveType::Vec(id)
        | DeriveType::Option(id)
        | DeriveType::Secret(id)
        | DeriveType::Ref(id)
        | DeriveType::Array { elem: id, .. } => refs.push(*id),
        DeriveType::Result(a, b) => refs.extend([*a, *b]),
        DeriveType::Tuple(ids) => refs.extend(ids.iter().copied()),
        DeriveType::Struct(s) => {
            refs.extend(s.fields.iter().map(|f| f.ty));
        }
        DeriveType::Enum(e) => {
            for v in &e.variants {
                refs.extend(v.fields.iter().map(|f| f.ty));
            }
        }
        _ => {}
    }
    if refs.into_iter().any(|id| id as usize >= count) {
        return Err("derive schema contains an out-of-range type reference".into());
    }
    Ok(())
}

fn encode_type(out: &mut Vec<u8>, ty: &DeriveType) {
    match ty {
        DeriveType::Unit => out.push(0),
        DeriveType::Bool => out.push(1),
        DeriveType::Char => out.push(2),
        DeriveType::Int { bits, signed } => {
            out.push(3);
            out.push(*bits);
            out.push(u8::from(*signed));
        }
        DeriveType::Float { bits } => {
            out.push(4);
            out.push(*bits);
        }
        DeriveType::Str => out.push(5),
        DeriveType::String => out.push(6),
        DeriveType::Bytes => out.push(7),
        DeriveType::Vec(id) => {
            out.push(8);
            put_u32(out, *id);
        }
        DeriveType::Array { elem, len } => {
            out.push(9);
            put_u32(out, *elem);
            put_u64(out, *len);
        }
        DeriveType::Tuple(ids) => {
            out.push(10);
            put_u32(out, ids.len() as u32);
            for id in ids {
                put_u32(out, *id);
            }
        }
        DeriveType::Option(id) => {
            out.push(11);
            put_u32(out, *id);
        }
        DeriveType::Result(ok, err) => {
            out.push(12);
            put_u32(out, *ok);
            put_u32(out, *err);
        }
        DeriveType::Secret(id) => {
            out.push(13);
            put_u32(out, *id);
        }
        DeriveType::Ref(id) => {
            out.push(18);
            put_u32(out, *id);
        }
        DeriveType::Struct(s) => {
            out.push(14);
            put_str(out, &s.name);
            put_u32(out, s.fields.len() as u32);
            for field in &s.fields {
                encode_field(out, field);
            }
        }
        DeriveType::Enum(e) => {
            out.push(15);
            put_str(out, &e.name);
            put_u32(out, e.variants.len() as u32);
            for variant in &e.variants {
                put_str(out, &variant.name);
                put_str(out, &variant.wire);
                out.push(u8::from(variant.named));
                out.push(variant.flags);
                put_u32(out, variant.fields.len() as u32);
                for field in &variant.fields {
                    encode_field(out, field);
                }
            }
        }
        DeriveType::Generic(name) => {
            out.push(16);
            put_str(out, name);
        }
        DeriveType::Opaque(name) => {
            out.push(17);
            put_str(out, name);
        }
    }
}

fn encode_field(out: &mut Vec<u8>, field: &DeriveField) {
    put_str(out, &field.name);
    put_str(out, &field.wire);
    out.push(field.flags);
    put_u32(out, field.ty);
}

fn decode_type(c: &mut Cursor<'_>) -> Result<DeriveType, String> {
    Ok(match c.u8()? {
        0 => DeriveType::Unit,
        1 => DeriveType::Bool,
        2 => DeriveType::Char,
        3 => DeriveType::Int {
            bits: c.u8()?,
            signed: c.u8()? != 0,
        },
        4 => DeriveType::Float { bits: c.u8()? },
        5 => DeriveType::Str,
        6 => DeriveType::String,
        7 => DeriveType::Bytes,
        8 => DeriveType::Vec(c.u32()?),
        9 => DeriveType::Array {
            elem: c.u32()?,
            len: c.u64()?,
        },
        10 => {
            let n = c.u32()? as usize;
            if n > 1_000_000 {
                return Err("derive tuple has too many fields".into());
            }
            DeriveType::Tuple((0..n).map(|_| c.u32()).collect::<Result<_, _>>()?)
        }
        11 => DeriveType::Option(c.u32()?),
        12 => DeriveType::Result(c.u32()?, c.u32()?),
        13 => DeriveType::Secret(c.u32()?),
        18 => DeriveType::Ref(c.u32()?),
        14 => {
            let name = c.string()?;
            let n = c.u32()? as usize;
            if n > 1_000_000 {
                return Err("derive struct has too many fields".into());
            }
            let mut fields = Vec::with_capacity(n.min(4096));
            for _ in 0..n {
                fields.push(decode_field(c)?);
            }
            DeriveType::Struct(DeriveStruct { name, fields })
        }
        15 => {
            let name = c.string()?;
            let n = c.u32()? as usize;
            if n > 1_000_000 {
                return Err("derive enum has too many variants".into());
            }
            let mut variants = Vec::with_capacity(n.min(4096));
            for _ in 0..n {
                let variant_name = c.string()?;
                let wire = c.string()?;
                let named = c.u8()? != 0;
                let flags = c.u8()?;
                let fields_n = c.u32()? as usize;
                if fields_n > 1_000_000 {
                    return Err("derive variant has too many fields".into());
                }
                let mut fields = Vec::with_capacity(fields_n.min(4096));
                for _ in 0..fields_n {
                    fields.push(decode_field(c)?);
                }
                variants.push(DeriveVariant {
                    name: variant_name,
                    wire,
                    named,
                    flags,
                    fields,
                });
            }
            DeriveType::Enum(DeriveEnum { name, variants })
        }
        16 => DeriveType::Generic(c.string()?),
        17 => DeriveType::Opaque(c.string()?),
        _ => return Err("unknown derive type tag".into()),
    })
}

fn decode_field(c: &mut Cursor<'_>) -> Result<DeriveField, String> {
    Ok(DeriveField {
        name: c.string()?,
        wire: c.string()?,
        flags: c.u8()?,
        ty: c.u32()?,
    })
}

fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, value: &str) {
    put_u32(out, value.len() as u32);
    out.extend_from_slice(value.as_bytes());
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.at)
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .at
            .checked_add(n)
            .ok_or_else(|| "derive schema length overflow".to_string())?;
        if end > self.bytes.len() {
            return Err("truncated derive schema".into());
        }
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn string(&mut self) -> Result<String, String> {
        let n = self.u32()? as usize;
        if n > 16 * 1024 * 1024 {
            return Err("derive schema string is too large".into());
        }
        String::from_utf8(self.take(n)?.to_vec())
            .map_err(|_| "derive schema name is not UTF-8".into())
    }
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 15) as usize] as char);
    }
    out
}

pub fn hex_decode(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) || text.len() > 64 * 1024 * 1024 {
        return Err("invalid derive schema hex length".into());
    }
    let mut out = Vec::with_capacity(text.len() / 2);
    for pair in text.as_bytes().as_chunks::<2>().0 {
        let hi = hex_digit(pair[0])?;
        let lo = hex_digit(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_digit(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err("invalid derive schema hex digit".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schema_round_trip_and_bounds_are_checked() {
        let schema = DeriveSchema::new(
            vec![
                DeriveType::Int {
                    bits: 64,
                    signed: true,
                },
                DeriveType::Struct(DeriveStruct {
                    name: "P".into(),
                    fields: vec![DeriveField {
                        name: "x".into(),
                        wire: "x".into(),
                        ty: 0,
                        flags: 0,
                    }],
                }),
            ],
            1,
        );
        let encoded = schema.operation("debug");
        let (op, decoded) = DeriveSchema::parse_operation(&encoded).unwrap();
        assert_eq!(op, "debug");
        assert_eq!(decoded, schema);
        assert!(DeriveSchema::parse_operation("debug:00").is_err());
    }
}
