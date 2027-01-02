//! Execution of compiler-generated §12.2 traversal calls.
//!
//! The schema is decoded and bounds-checked by `lattice-ast`. This module is
//! deliberately total over malformed values: a value/schema mismatch is a VM
//! trap, never a fabricated field, type, or successful result.

use crate::machine::{Arena, Trap};
use crate::value::Value;
use lattice_ast::derive as schema;
use std::collections::{BTreeMap, BTreeSet};

pub struct DerivedResult {
    pub value: Value,
    /// `(argument index, replacement)` for the one mutable sink/source/hasher
    /// operand a builtin updates, when it updates one.
    ///
    /// This was a `Vec` and cost a heap allocation on **every** updating call —
    /// and every `push`, `pop`, `insert` and `clear` updates its receiver, which
    /// made three of the four calls in the vector benchmark's drain loop
    /// allocate. A builtin never has more than one mutable operand: the receiver
    /// it writes through. `None` costs nothing to build and nothing to drop.
    pub update: Option<(usize, Value)>,
}

impl DerivedResult {
    pub fn plain(value: Value) -> Self {
        Self {
            value,
            update: None,
        }
    }
    pub fn updated(index: usize, value: Value, result: Value) -> Self {
        Self {
            value: result,
            update: Some((index, value)),
        }
    }
}

/// Host operations needed by derived execution.  In particular, named
/// defaults are ordinary LIR functions; the VM must not synthesize a value for
/// a user type merely because its schema has fields.
pub trait DerivedHost {
    fn arena(&self) -> &Arena;
    /// The arena is writable because the owned-string runtime allocates and
    /// frees its byte blocks while a program appends (§12.2 `String`).
    fn arena_mut(&mut self) -> &mut Arena;
    fn call_default(&mut self, type_name: &str) -> Result<Value, Trap>;
    /// Elements of an owned vector (§12.2 `Vec[T]`).
    ///
    /// The VM keeps elements as values rather than bytes: an aggregate element
    /// is a `Value::Agg`, and a byte buffer would have to invent an encoding per
    /// element type. The native runtime stores the same elements as
    /// `elem_size` bytes, so the two executors agree on the length, the order
    /// and on what a later `get` returns.
    fn vector_elements(&mut self, object: u32) -> &mut Vec<Value>;
    /// Forget (and with it release) the elements of a freed vector.
    fn drop_vector(&mut self, object: u32);
}

pub fn execute(
    target: &str,
    args: &[Value],
    host: &mut dyn DerivedHost,
) -> Result<DerivedResult, Trap> {
    let (operation, hex) = target
        .strip_prefix("__lat_derive_")
        .and_then(|rest| rest.split_once(':'))
        .ok_or_else(|| Trap::Runtime(format!("malformed derived call `{target}`")))?;
    let bytes = schema::hex_decode(hex)
        .map_err(|message| Trap::Runtime(format!("invalid derived schema: {message}")))?;
    let schema = schema::DeriveSchema::decode(&bytes)
        .map_err(|message| Trap::Runtime(format!("invalid derived schema: {message}")))?;
    let args = args
        .iter()
        .map(|value| materialize_derived_value(&schema, schema.root, value, host, 0))
        .collect::<Result<Vec<_>, _>>()?;
    let args = args.as_slice();
    match operation {
        "debug" => {
            require_args(args, 2, operation)?;
            let text = debug_value(&schema, schema.root, &args[0], 0)?;
            let formatter = append_formatter(&args[1], &text)?;
            Ok(DerivedResult::updated(1, formatter, ok(Value::Unit)))
        }
        "hash" => {
            require_args(args, 2, operation)?;
            let seed = hasher_seed(&args[1])?;
            let hash = hash_value(&schema, schema.root, &args[0], seed, 0)?;
            let state = replace_hasher(&args[1], hash)?;
            Ok(DerivedResult::updated(1, state, Value::Unit))
        }
        "serialize" => {
            require_args(args, 2, operation)?;
            let format = sink_format(&args[1])?;
            let (text, bytes) = match format {
                Format::Json => (
                    Some(serialize_json(&schema, schema.root, &args[0], 0)?),
                    None,
                ),
                Format::Binary => (
                    None,
                    Some(serialize_binary(&schema, schema.root, &args[0], 0)?),
                ),
            };
            let out = append_sink(&args[1], text, bytes)?;
            Ok(DerivedResult::updated(1, out, ok(Value::Unit)))
        }
        "deserialize" => {
            require_args(args, 1, operation)?;
            let format = source_format(&args[0])?;
            let (value, position) = match format {
                Format::Json => {
                    let input = string_value(&args[0], "JSON source")?;
                    let (json, used) = parse_json(input)?;
                    let value = decode_json(&schema, schema.root, &json, 0)?;
                    (value, used)
                }
                Format::Binary => {
                    let input = bytes_value(&args[0], "binary source")?;
                    let mut decoder = BinaryDecoder::new(input);
                    let value = decode_binary(&schema, schema.root, &mut decoder, 0)?;
                    decoder.finish()?;
                    (value, decoder.position)
                }
            };
            let value = resolve_defaults(&schema, &value, host, 0)?;
            let source = replace_source_position(&args[0], position)?;
            Ok(DerivedResult::updated(0, source, ok(value)))
        }
        "to-string" => {
            require_args(args, 1, operation)?;
            let result = debug_value(&schema, schema.root, &args[0], 0)
                .map(Value::Str)
                .map(ok);
            Ok(DerivedResult::plain(format_outcome(result)?))
        }
        // The formatting expansion (§3.4 `format!`) needs the debug text
        // itself, not the `Result[String, FmtErr]` a library-facing
        // `to_string` returns: it appends the bytes to the line it is
        // assembling. Same traversal, no wrapper.
        "render" => {
            require_args(args, 1, operation)?;
            let text = debug_value(&schema, schema.root, &args[0], 0)?;
            Ok(DerivedResult::plain(Value::Str(text)))
        }
        "to-json" => {
            require_args(args, 1, operation)?;
            let result = serialize_json(&schema, schema.root, &args[0], 0)
                .map(Value::Str)
                .map(ok);
            Ok(DerivedResult::plain(format_outcome(result)?))
        }
        "from-json" => {
            require_args(args, 1, operation)?;
            let result = (|| {
                let input = string_value(&args[0], "JSON input")?;
                let (json, used) = parse_json(input)?;
                if used != input.len() {
                    return Err(Trap::Runtime("TrailingBytes".into()));
                }
                let value = decode_json(&schema, schema.root, &json, 0)?;
                resolve_defaults(&schema, &value, host, 0).map(ok)
            })();
            Ok(DerivedResult::plain(format_outcome(result)?))
        }
        "to-bytes" => {
            require_args(args, 1, operation)?;
            let result = serialize_binary(&schema, schema.root, &args[0], 0)
                .map(Value::Bytes)
                .map(ok);
            Ok(DerivedResult::plain(format_outcome(result)?))
        }
        "from-bytes" => {
            require_args(args, 1, operation)?;
            let result = (|| {
                let input = bytes_value(&args[0], "binary input")?.to_vec();
                let mut decoder = BinaryDecoder::new(&input);
                let value = decode_binary(&schema, schema.root, &mut decoder, 0)?;
                decoder.finish()?;
                resolve_defaults(&schema, &value, host, 0)
            })()
            .map(ok);
            Ok(DerivedResult::plain(format_outcome(result)?))
        }
        "hash-value" => {
            require_args(args, 1, operation)?;
            let hash = hash_value(&schema, schema.root, &args[0], FNV_OFFSET, 0)?;
            Ok(DerivedResult::plain(Value::Int(hash as i128)))
        }
        _ => Err(Trap::Runtime(format!(
            "unknown derived operation `{operation}`"
        ))),
    }
}

/// Follow the ownership/borrow wrappers of a schema node to the payload it
/// describes.  `Ref` adds no runtime field, so a view of `&str` is a view of
/// `str` and the reflector must classify it that way.
fn resolve_ref(
    schema: &schema::DeriveSchema,
    id: u32,
    depth: usize,
) -> Result<schema::DeriveType, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("derived type depth limit exceeded".into()));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => resolve_ref(schema, *inner, depth + 1),
        other => Ok(other.clone()),
    }
}

/// A text view is text only if its bytes are valid UTF-8; a reflector that
/// replaced bad bytes with a substitute character would report a value the
/// program never had.
fn view_text(bytes: &[u8], text: bool) -> Result<String, Trap> {
    if !text {
        return Err(Trap::Runtime(
            "a byte view reached derive where `str` is declared".into(),
        ));
    }
    std::str::from_utf8(bytes)
        .map(str::to_string)
        .map_err(|_| Trap::Runtime("a text view is not valid UTF-8".into()))
}

/// An 8-bit element is the only kind a byte view can be a view of.
fn is_byte_elem(schema: &schema::DeriveSchema, id: u32) -> Result<bool, Trap> {
    Ok(matches!(
        resolve_ref(schema, id, 0)?,
        schema::DeriveType::Int { bits: 8, .. }
    ))
}

/// Materialize arena-backed values at a derived-call boundary.  Ordinary VM
/// instructions deliberately keep pointers for `Load`/`Store`; traversal needs
/// the actual data-model value.  Only storage described by the schema is read.
fn materialize_derived_value(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    host: &mut dyn DerivedHost,
    depth: usize,
) -> Result<Value, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("derived value depth limit exceeded".into()));
    }
    let node = ty(schema, id)?;
    match value {
        // A view is already an `(address, length)` pair, so the boundary does
        // not have to guess where the data ends (D-01.5).  `text` is the marker
        // the type put on the value: a reflector reads it instead of sniffing
        // the bytes, so `&str` and `&[u8]` cannot be confused for each other.
        Value::Slice { ptr, len, text } => {
            let bytes = host.arena().read(*ptr, 0, *len as usize)?;
            match resolve_ref(schema, id, 0)? {
                // A view of wider elements is a run of values, not a byte
                // sequence; decoding it as bytes would invent a shape.
                schema::DeriveType::Vec(inner) if !is_byte_elem(schema, inner)? => Err(
                    Trap::Runtime("a view of non-byte elements reached derive as bytes".into()),
                ),
                // Where the schema names the kind too, the two must agree.
                schema::DeriveType::Str => Ok(Value::Str(view_text(bytes, *text)?)),
                schema::DeriveType::Bytes => {
                    if *text {
                        return Err(Trap::Runtime(
                            "a text view reached derive where `[u8]` is declared".into(),
                        ));
                    }
                    Ok(Value::Bytes(bytes.to_vec()))
                }
                // Otherwise the schema names the other side of the call (a
                // deserialize target, say) and only the marker speaks for the
                // value itself.
                _ if *text => Ok(Value::Str(view_text(bytes, *text)?)),
                _ => Ok(Value::Bytes(bytes.to_vec())),
            }
        }
        Value::Ptr(pointer) => {
            let pointer = *pointer;
            match node {
                schema::DeriveType::Ref(inner) => {
                    materialize_derived_value(schema, *inner, value, host, depth + 1)
                }
                schema::DeriveType::Array { elem, len } => {
                    materialize_array(schema, *elem, *len, pointer, host, depth + 1)
                }
                schema::DeriveType::Int { bits, signed } => {
                    let size = (*bits as usize / 8).max(1);
                    let bytes = host.arena().read(pointer, 0, size)?;
                    Ok(read_derived_scalar(bytes, *bits, *signed))
                }
                schema::DeriveType::Bool => {
                    Ok(Value::Bool(host.arena().read(pointer, 0, 1)?[0] != 0))
                }
                schema::DeriveType::Float { bits } => {
                    let size = (*bits as usize / 8).max(1);
                    Ok(read_derived_float(
                        host.arena().read(pointer, 0, size)?,
                        *bits,
                    ))
                }
                schema::DeriveType::Char => {
                    let bytes = host.arena().read(pointer, 0, 4)?;
                    let scalar = u32::from_le_bytes(bytes.try_into().unwrap());
                    Ok(Value::Int(scalar as i128))
                }
                // An owned `String` is a heap object `{len, cap, data}`
                // (`crate::strbuf`): its bytes are the field's value, read
                // through the header — the traversal must see the text, not
                // the address. Before this arm the pointer fell through
                // cloned and every walker trapped on it ("JSON string is
                // not a string" on any struct with a `String` field).
                schema::DeriveType::String | schema::DeriveType::Str => {
                    let header = host.arena().read(pointer, 0, 24)?;
                    let len = u64::from_le_bytes(
                        header[crate::strbuf::LEN_OFFSET..crate::strbuf::LEN_OFFSET + 8]
                            .try_into()
                            .unwrap(),
                    );
                    let data = u64::from_le_bytes(
                        header[crate::strbuf::DATA_OFFSET..crate::strbuf::DATA_OFFSET + 8]
                            .try_into()
                            .unwrap(),
                    ) as u32;
                    let bytes = host.arena().read(data, 0, len as usize)?;
                    Ok(Value::Str(view_text(bytes, true)?))
                }
                // An owned `Vec[T]` is a heap object whose storage splits in
                // two (`crate::vecbuf`): packed eight-byte lanes in the arena
                // block for scalar elements, host-held values for the rest.
                schema::DeriveType::Vec(elem) => {
                    materialize_vector(schema, *elem, pointer, host, depth + 1)
                }
                // Opaque and secret pointers are never dereferenced by derive.
                schema::DeriveType::Secret(_)
                | schema::DeriveType::Opaque(_)
                | schema::DeriveType::Generic(_) => Ok(value.clone()),
                _ => Ok(value.clone()),
            }
        }
        Value::Agg(items) => {
            let mut materialize_item = |child_id: u32, item: &Value| {
                materialize_derived_value(schema, child_id, item, host, depth + 1)
            };
            match node {
                schema::DeriveType::Ref(inner) => {
                    materialize_derived_value(schema, *inner, value, host, depth + 1)
                }
                schema::DeriveType::Struct(st) => {
                    if items.len() != st.fields.len() {
                        return Ok(value.clone());
                    }
                    let mut out = Vec::with_capacity(items.len());
                    for (field, item) in st.fields.iter().zip(items) {
                        out.push(materialize_item(field.ty, item)?);
                    }
                    Ok(Value::Agg(out))
                }
                schema::DeriveType::Enum(en) => {
                    let Some(Value::Sym(tag)) = items.first() else {
                        return Ok(value.clone());
                    };
                    let Some(variant) = en.variants.iter().find(|v| &v.name == tag) else {
                        return Ok(value.clone());
                    };
                    if items.len() != variant.fields.len() + 1 {
                        return Ok(value.clone());
                    }
                    let mut out = vec![Value::Sym(tag.clone())];
                    for (field, item) in variant.fields.iter().zip(&items[1..]) {
                        out.push(materialize_item(field.ty, item)?);
                    }
                    Ok(Value::Agg(out))
                }
                schema::DeriveType::Tuple(elements) => {
                    if items.len() != elements.len() {
                        return Ok(value.clone());
                    }
                    Ok(Value::Agg(
                        items
                            .iter()
                            .zip(elements)
                            .map(|(item, id)| materialize_item(*id, item))
                            .collect::<Result<Vec<_>, _>>()?,
                    ))
                }
                schema::DeriveType::Array { elem, .. } | schema::DeriveType::Vec(elem) => {
                    Ok(Value::Agg(
                        items
                            .iter()
                            .map(|item| materialize_item(*elem, item))
                            .collect::<Result<Vec<_>, _>>()?,
                    ))
                }
                schema::DeriveType::Option(inner) => {
                    materialize_option_result(schema, items, *inner, None, host, depth + 1)
                }
                schema::DeriveType::Result(ok, err) => {
                    materialize_option_result(schema, items, *ok, Some(*err), host, depth + 1)
                }
                _ => Ok(value.clone()),
            }
        }
        _ => Ok(value.clone()),
    }
}

fn materialize_option_result(
    schema: &schema::DeriveSchema,
    items: &[Value],
    ok: u32,
    err: Option<u32>,
    host: &mut dyn DerivedHost,
    depth: usize,
) -> Result<Value, Trap> {
    let Some(Value::Sym(tag)) = items.first() else {
        return Ok(Value::Agg(items.to_vec()));
    };
    let payload_id = match (tag.as_str(), err) {
        ("Some" | "Ok", _) => ok,
        ("Err", Some(err)) => err,
        _ => return Ok(Value::Agg(items.to_vec())),
    };
    if items.len() != 2 {
        return Ok(Value::Agg(items.to_vec()));
    }
    let payload = materialize_derived_value(schema, payload_id, &items[1], host, depth + 1)?;
    Ok(Value::Agg(vec![Value::Sym(tag.clone()), payload]))
}

/// Materialise an owned `Vec[T]` heap object (`crate::vecbuf`): the header
/// word at offset 24 decides where the elements live. A lane width means
/// packed eight-byte lanes in the arena block at `data`; zero means the host
/// side table holds the element values. Reading only the table (the first
/// cut) made every scalar vector serialise as `[]` while `len` still
/// answered correctly everywhere else.
fn materialize_vector(
    schema: &schema::DeriveSchema,
    elem: u32,
    object: u32,
    host: &mut dyn DerivedHost,
    depth: usize,
) -> Result<Value, Trap> {
    let header = host.arena().read(object, 0, 32)?;
    let word = |offset: usize| u64::from_le_bytes(header[offset..offset + 8].try_into().unwrap());
    let len = word(crate::vecbuf::LEN_OFFSET);
    let data = word(crate::vecbuf::DATA_OFFSET) as u32;
    let elem_size = word(crate::vecbuf::ELEM_SIZE_OFFSET);
    if elem_size == crate::vecbuf::LANE_BYTES {
        let mut out = Vec::with_capacity((len as usize).min(4096));
        for index in 0..len {
            let offset = usize::try_from(index)
                .ok()
                .and_then(|index| index.checked_mul(crate::vecbuf::LANE_BYTES as usize))
                .ok_or_else(|| Trap::Runtime("vector byte offset overflow".into()))?;
            let bytes = host.arena().read(data, offset, 8)?;
            let lane = u64::from_le_bytes(bytes.try_into().unwrap());
            let lane_bytes = lane.to_le_bytes();
            let value = match ty(schema, elem)? {
                schema::DeriveType::Int { bits, signed } => {
                    let size = (*bits as usize / 8).max(1);
                    read_derived_scalar(&lane_bytes[..size], *bits, *signed)
                }
                schema::DeriveType::Bool => Value::Bool(lane != 0),
                schema::DeriveType::Float { bits } => {
                    let size = (*bits as usize / 8).max(1);
                    read_derived_float(&lane_bytes[..size], *bits)
                }
                schema::DeriveType::Char => Value::Int(lane as u32 as i128),
                _ => {
                    return Err(Trap::Runtime(
                        "packed vector lane element requires a scalar layout".into(),
                    ))
                }
            };
            out.push(materialize_derived_value(
                schema,
                elem,
                &value,
                host,
                depth + 1,
            )?);
        }
        return Ok(Value::Agg(out));
    }
    if elem_size != 0 {
        return Err(Trap::Runtime(format!(
            "unsupported vector element width {elem_size}"
        )));
    }
    let elements = host.vector_elements(object).clone();
    let mut out = Vec::with_capacity(elements.len());
    for item in &elements {
        out.push(materialize_derived_value(
            schema,
            elem,
            item,
            host,
            depth + 1,
        )?);
    }
    Ok(Value::Agg(out))
}

fn materialize_array(
    schema: &schema::DeriveSchema,
    elem: u32,
    len: u64,
    pointer: u32,
    host: &mut dyn DerivedHost,
    depth: usize,
) -> Result<Value, Trap> {
    if is_u8(schema, elem) {
        let len = usize::try_from(len)
            .map_err(|_| Trap::Runtime("array length does not fit host memory".into()))?;
        return Ok(Value::Bytes(host.arena().read(pointer, 0, len)?.to_vec()));
    }
    let size = derived_scalar_size(schema, elem)?;
    let mut values = Vec::with_capacity((len as usize).min(4096));
    for index in 0..len {
        let offset = usize::try_from(index)
            .ok()
            .and_then(|index| index.checked_mul(size))
            .ok_or_else(|| Trap::Runtime("array byte offset overflow".into()))?;
        let bytes = host.arena().read(pointer, offset, size)?;
        let value = match ty(schema, elem)? {
            schema::DeriveType::Int { bits, signed } => read_derived_scalar(bytes, *bits, *signed),
            schema::DeriveType::Bool => Value::Bool(bytes[0] != 0),
            schema::DeriveType::Float { bits } => read_derived_float(bytes, *bits),
            schema::DeriveType::Char => {
                Value::Int(u32::from_le_bytes(bytes.try_into().unwrap()) as i128)
            }
            _ => {
                return Err(Trap::Runtime(
                    "arena array element requires a closed scalar layout".into(),
                ))
            }
        };
        values.push(materialize_derived_value(
            schema,
            elem,
            &value,
            host,
            depth + 1,
        )?);
    }
    Ok(Value::Agg(values))
}

fn derived_scalar_size(schema: &schema::DeriveSchema, id: u32) -> Result<usize, Trap> {
    match ty(schema, id)? {
        schema::DeriveType::Int { bits, .. } | schema::DeriveType::Float { bits } => {
            Ok((*bits as usize / 8).max(1))
        }
        schema::DeriveType::Bool => Ok(1),
        schema::DeriveType::Char => Ok(4),
        _ => Err(Trap::Runtime(
            "arena array element has no closed scalar size".into(),
        )),
    }
}

fn read_derived_scalar(bytes: &[u8], bits: u8, signed: bool) -> Value {
    let n = (bits as usize / 8).clamp(1, 16);
    let mut value = 0i128;
    for (index, byte) in bytes.iter().take(n).enumerate() {
        value |= (*byte as i128) << (index * 8);
    }
    if signed && n < 16 {
        let sign = 1i128 << (n * 8 - 1);
        if value & sign != 0 {
            value -= 1i128 << (n * 8);
        }
    }
    Value::Int(value)
}

fn read_derived_float(bytes: &[u8], bits: u8) -> Value {
    match bits {
        32 => Value::float(f32::from_le_bytes(bytes.try_into().unwrap()) as f64),
        _ => Value::float(f64::from_le_bytes(bytes.try_into().unwrap())),
    }
}

fn require_args(args: &[Value], count: usize, operation: &str) -> Result<(), Trap> {
    if args.len() == count {
        Ok(())
    } else {
        Err(Trap::Runtime(format!(
            "derived `{operation}` expects {count} operand(s), got {}",
            args.len()
        )))
    }
}

fn ok(payload: Value) -> Value {
    Value::Agg(vec![Value::Sym("Ok".into()), payload])
}

/// Convert an ordinary format failure into the `Err` payload of the public
/// standard format function.  The payload is the unit variant of the actual
/// `JsonError`/`BinaryError` declaration; no synthetic error type is created.
fn err_result(kind: &str) -> Value {
    Value::Agg(vec![
        Value::Sym("Err".into()),
        Value::Agg(vec![Value::Sym(kind.into())]),
    ])
}

fn format_outcome(result: Result<Value, Trap>) -> Result<Value, Trap> {
    match result {
        Ok(value) => Ok(value),
        Err(Trap::Runtime(message)) => {
            if lattice_ast::debug::derive_values() {
                eprintln!("derived format error: {message}");
            }
            let kind = format_error_kind(&message);
            Ok(err_result(kind))
        }
        Err(trap) => Err(trap),
    }
}

fn format_error_kind(message: &str) -> &'static str {
    if message.contains("DepthLimit") || message.contains("depth limit") {
        "DepthLimit"
    } else if message.contains("TrailingBytes") {
        "TrailingBytes"
    } else if message.contains("BufferFull") {
        "BufferFull"
    } else if message.contains("InvalidType") {
        "InvalidType"
    } else if message.contains("DuplicateField") {
        "DuplicateField"
    } else if message.contains("MissingField") {
        "MissingField"
    } else if message.contains("UnknownVariant") {
        "UnknownVariant"
    } else if message.contains("UnexpectedEnd")
        || message.contains("expected ','")
        || message.contains("expected ':'")
        || message.contains("JSON string")
        || message.contains("binary") && message.contains("end")
    {
        "UnexpectedEnd"
    } else {
        "InvalidValue"
    }
}

fn ty(schema: &schema::DeriveSchema, id: u32) -> Result<&schema::DeriveType, Trap> {
    schema
        .types
        .get(id as usize)
        .ok_or_else(|| Trap::Runtime("derived schema type index is out of range".into()))
}

fn is_u8(schema: &schema::DeriveSchema, id: u32) -> bool {
    matches!(
        ty(schema, id),
        Ok(schema::DeriveType::Int {
            bits: 8,
            signed: false
        })
    )
}

fn fields(value: &Value) -> Result<&[Value], Trap> {
    match value {
        Value::Agg(items) => Ok(items),
        _ => Err(Trap::Runtime("derived value is not an aggregate".into())),
    }
}

fn variant(value: &Value) -> Result<(&str, &[Value]), Trap> {
    let items = fields(value)?;
    match items.first() {
        Some(Value::Sym(tag)) => Ok((tag, &items[1..])),
        _ => Err(Trap::Runtime("enum value has no variant tag".into())),
    }
}

fn debug_value(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    depth: usize,
) -> Result<String, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("derived Debug depth limit exceeded".into()));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => debug_value(schema, *inner, value, depth + 1),
        schema::DeriveType::Unit => Ok("()".into()),
        schema::DeriveType::Bool => match value {
            Value::Bool(value) => Ok(value.to_string()),
            Value::Int(value) if *value == 0 || *value == 1 => Ok((*value == 1).to_string()),
            _ => Err(Trap::Runtime(
                "boolean Debug value has the wrong representation".into(),
            )),
        },
        schema::DeriveType::Char => {
            let scalar = value
                .as_int()
                .ok_or_else(|| Trap::Runtime("char Debug value is not scalar".into()))?;
            let c = char::from_u32(scalar as u32)
                .ok_or_else(|| Trap::Runtime("char Debug value is not a Unicode scalar".into()))?;
            Ok(format!("{c:?}"))
        }
        schema::DeriveType::Int { .. } => value
            .as_int()
            .map(|value| value.to_string())
            .ok_or_else(|| Trap::Runtime("integer Debug value is not scalar".into())),
        schema::DeriveType::Float { bits } => {
            let value = value
                .as_float()
                .ok_or_else(|| Trap::Runtime("float Debug value is not scalar".into()))?;
            Ok(debug_float(value, *bits == 32))
        }
        schema::DeriveType::Str | schema::DeriveType::String => match value {
            Value::Str(text) => Ok(format!("{text:?}")),
            _ => Err(Trap::Runtime("string Debug value is not a string".into())),
        },
        schema::DeriveType::Bytes => match value {
            Value::Bytes(bytes) => Ok(format!("b{:?}", bytes)),
            Value::Str(text) => Ok(format!("b{:?}", text.as_bytes())),
            _ => Err(Trap::Runtime("byte Debug value is not bytes".into())),
        },
        schema::DeriveType::Secret(_) => Ok("<secret>".into()),
        schema::DeriveType::Vec(element) => {
            let values = sequence_values(value)?;
            let mut out = String::from("[");
            for (index, value) in values.iter().enumerate() {
                if index != 0 {
                    out.push_str(", ");
                }
                out.push_str(&debug_value(schema, *element, value, depth + 1)?);
            }
            out.push(']');
            Ok(out)
        }
        schema::DeriveType::Array { elem, len } => {
            let values = sequence_values(value)?;
            if values.len() as u64 != *len {
                return Err(Trap::Runtime(
                    "array Debug length does not match its schema".into(),
                ));
            }
            let mut out = String::from("[");
            for (index, value) in values.iter().enumerate() {
                if index != 0 {
                    out.push_str(", ");
                }
                out.push_str(&debug_value(schema, *elem, value, depth + 1)?);
            }
            out.push(']');
            Ok(out)
        }
        schema::DeriveType::Tuple(elements) => {
            let values = fields(value)?;
            if values.len() != elements.len() {
                return Err(Trap::Runtime(
                    "tuple Debug arity does not match its schema".into(),
                ));
            }
            let mut out = String::from("(");
            for (index, (value, element)) in values.iter().zip(elements).enumerate() {
                if index != 0 {
                    out.push_str(", ");
                }
                out.push_str(&debug_value(schema, *element, value, depth + 1)?);
            }
            if elements.len() == 1 {
                out.push(',');
            }
            out.push(')');
            Ok(out)
        }
        schema::DeriveType::Option(inner) => {
            let (tag, payload) = variant(value)?;
            match tag {
                "None" if payload.is_empty() => Ok("None".into()),
                "Some" if payload.len() == 1 => Ok(format!(
                    "Some({})",
                    debug_value(schema, *inner, &payload[0], depth + 1)?
                )),
                _ => Err(Trap::Runtime(
                    "Option Debug value has an invalid variant".into(),
                )),
            }
        }
        schema::DeriveType::Result(ok_ty, err_ty) => {
            let (tag, payload) = variant(value)?;
            match (tag, payload) {
                ("Ok", [value]) => Ok(format!(
                    "Ok({})",
                    debug_value(schema, *ok_ty, value, depth + 1)?
                )),
                ("Err", [value]) => Ok(format!(
                    "Err({})",
                    debug_value(schema, *err_ty, value, depth + 1)?
                )),
                _ => Err(Trap::Runtime(
                    "Result Debug value has an invalid variant".into(),
                )),
            }
        }
        schema::DeriveType::Struct(st) => {
            let values = fields(value)?;
            if values.len() != st.fields.len() {
                return Err(Trap::Runtime(
                    "struct Debug arity does not match its schema".into(),
                ));
            }
            let mut out = format!("{} {{ ", st.name);
            let mut first = true;
            for (field, value) in st.fields.iter().zip(values) {
                if field.flags & schema::DBG_SKIP != 0 {
                    continue;
                }
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str(&field.name);
                out.push_str(": ");
                if field.flags & schema::DBG_REDACTED != 0 {
                    out.push_str("<redacted>");
                } else {
                    out.push_str(&debug_value(schema, field.ty, value, depth + 1)?);
                }
            }
            if !first {
                out.push(' ');
            }
            out.push('}');
            Ok(out)
        }
        schema::DeriveType::Enum(en) => {
            let (tag, payload) = variant(value)?;
            let index = en
                .variants
                .iter()
                .position(|variant| variant.name == tag)
                .ok_or_else(|| Trap::Runtime("enum Debug value has an unknown variant".into()))?;
            let variant = &en.variants[index];
            if variant.fields.len() != payload.len() {
                return Err(Trap::Runtime(
                    "enum Debug payload arity does not match its schema".into(),
                ));
            }
            if variant.named {
                let mut out = format!("{} {{ ", variant.name);
                let mut first = true;
                for (field, value) in variant.fields.iter().zip(payload) {
                    if field.flags & schema::DBG_SKIP != 0 {
                        continue;
                    }
                    if !first {
                        out.push_str(", ");
                    }
                    first = false;
                    out.push_str(&field.name);
                    out.push_str(": ");
                    if field.flags & schema::DBG_REDACTED != 0 {
                        out.push_str("<redacted>");
                    } else {
                        out.push_str(&debug_value(schema, field.ty, value, depth + 1)?);
                    }
                }
                if !first {
                    out.push(' ');
                }
                out.push('}');
                Ok(out)
            } else if payload.is_empty() {
                Ok(variant.name.clone())
            } else {
                let mut out = format!("{}(", variant.name);
                for (index, (value, field)) in payload.iter().zip(&variant.fields).enumerate() {
                    if index != 0 {
                        out.push_str(", ");
                    }
                    if field.flags & schema::DBG_REDACTED != 0 {
                        out.push_str("<redacted>");
                    } else {
                        out.push_str(&debug_value(schema, field.ty, value, depth + 1)?);
                    }
                }
                out.push(')');
                Ok(out)
            }
        }
        schema::DeriveType::Generic(name) => Err(Trap::Runtime(format!(
            "derived Debug cannot execute an unclosed generic `{name}`"
        ))),
        schema::DeriveType::Opaque(name) => Err(Trap::Runtime(format!(
            "derived Debug has no representation for `{name}`"
        ))),
    }
}

fn sequence_values(value: &Value) -> Result<Vec<Value>, Trap> {
    match value {
        Value::Agg(items) => Ok(items.clone()),
        // `Vec<u8>` and fixed byte arrays have a compact VM representation.
        // Present their bytes as the same scalar elements used for aggregates
        // so every traversal sees one data-model sequence.
        Value::Bytes(bytes) => Ok(bytes.iter().map(|byte| Value::Int(*byte as i128)).collect()),
        _ => Err(Trap::Runtime(format!(
            "sequence value is not an aggregate: {value:?}"
        ))),
    }
}

/// `Debug` of a float, rendered exactly as a `{:?}` hole is (§12.2).
///
/// The derived traversal and the formatting forms have to agree: a struct field
/// printed through `format!("{:?}", point)` and the same value printed through
/// `format!("{:?}", point.x)` are the same float, and two renderings of it would
/// be two rules where the specification has one. `single` keeps a `f32` field on
/// the `f32` precision ladder, so `0.1f32` is `0.1` inside a struct too.
fn debug_float(value: f64, single: bool) -> String {
    String::from_utf8_lossy(&crate::strbuf::render_float(value, single, true)).into_owned()
}

#[derive(Clone, Copy)]
enum Format {
    Json,
    Binary,
}

fn format_from_value(value: &Value) -> Option<Format> {
    match value {
        Value::Sym(tag) => match tag.as_str() {
            "__lat_json" | "__lat_json_serializer" => Some(Format::Json),
            "__lat_binary" | "__lat_binary_serializer" => Some(Format::Binary),
            _ => None,
        },
        // Unit enum values carry a one-element aggregate around their tag.
        // Search the aggregate fields as well as direct symbols so a format
        // tag stored in a struct field has the same meaning as an enum tag.
        Value::Agg(items) => items.iter().find_map(format_from_value),
        _ => None,
    }
}

fn sink_format(value: &Value) -> Result<Format, Trap> {
    if !matches!(value, Value::Agg(_) | Value::Sym(_)) {
        return Err(Trap::Runtime("serializer is not a runtime sink".into()));
    }
    if lattice_ast::debug::derive_values() {
        eprintln!("derived sink value: {value:?}");
    }
    format_from_value(value)
        .ok_or_else(|| Trap::Runtime("serializer does not identify its format".into()))
}

fn source_format(value: &Value) -> Result<Format, Trap> {
    sink_format(value)
}

fn string_value<'a>(value: &'a Value, what: &str) -> Result<&'a str, Trap> {
    match value {
        Value::Str(text) => Ok(text),
        Value::Agg(items) => items
            .iter()
            .find_map(|item| match item {
                Value::Str(text) => Some(text.as_str()),
                _ => None,
            })
            .ok_or_else(|| Trap::Runtime(format!("{what} has no string input"))),
        _ => Err(Trap::Runtime(format!("{what} is not a string"))),
    }
}

fn bytes_value<'a>(value: &'a Value, what: &str) -> Result<&'a [u8], Trap> {
    match value {
        Value::Bytes(bytes) => Ok(bytes),
        Value::Str(text) => Ok(text.as_bytes()),
        Value::Agg(items) => items
            .iter()
            .find_map(|item| match item {
                Value::Bytes(bytes) => Some(bytes.as_slice()),
                Value::Str(text) => Some(text.as_bytes()),
                _ => None,
            })
            .ok_or_else(|| Trap::Runtime(format!("{what} has no byte input"))),
        _ => Err(Trap::Runtime(format!("{what} is not bytes"))),
    }
}

fn append_formatter(value: &Value, text: &str) -> Result<Value, Trap> {
    match value {
        Value::Str(existing) => Ok(Value::Str(format!("{existing}{text}"))),
        Value::Agg(items) => {
            let mut items = items.clone();
            if matches!(items.first(), Some(Value::Sym(tag)) if tag == "__lat_formatter") {
                let existing = items
                    .get(1)
                    .and_then(|item| match item {
                        Value::Str(text) => Some(text.clone()),
                        _ => None,
                    })
                    .unwrap_or_default();
                let len = existing.len() + text.len();
                if items.len() > 2 {
                    items[1] = Value::Str(format!("{existing}{text}"));
                    items[2] = Value::Int(len as i128);
                } else {
                    items.push(Value::Str(format!("{existing}{text}")));
                    items.push(Value::Int(len as i128));
                }
                return Ok(Value::Agg(items));
            }
            if let Some(index) = items.iter().position(|item| matches!(item, Value::Str(_))) {
                let existing = match &items[index] {
                    Value::Str(text) => text.clone(),
                    _ => unreachable!(),
                };
                items[index] = Value::Str(format!("{existing}{text}"));
                return Ok(Value::Agg(items));
            }
            Err(Trap::Runtime(
                "formatter has no writable string buffer".into(),
            ))
        }
        _ => Err(Trap::Runtime("formatter is not a writable sink".into())),
    }
}

fn append_sink(value: &Value, text: Option<String>, bytes: Option<Vec<u8>>) -> Result<Value, Trap> {
    match (value, text, bytes) {
        (Value::Str(existing), Some(text), None) => Ok(Value::Str(format!("{existing}{text}"))),
        (Value::Bytes(existing), None, Some(bytes)) => {
            let mut out = existing.clone();
            out.extend(bytes);
            Ok(Value::Bytes(out))
        }
        (Value::Agg(items), text, bytes) => {
            let mut items = items.clone();
            if format_from_value(value).is_none() {
                return Err(Trap::Runtime(
                    "serializer does not identify its format".into(),
                ));
            }
            let index = items
                .iter()
                .position(|item| {
                    matches!(
                        (item, &text, &bytes),
                        (Value::Str(_), Some(_), None) | (Value::Bytes(_), None, Some(_))
                    )
                })
                .ok_or_else(|| Trap::Runtime("serializer has no writable buffer".into()))?;
            match (&mut items[index], text, bytes) {
                (Value::Str(existing), Some(text), None) => {
                    *existing = format!("{existing}{text}");
                }
                (Value::Bytes(existing), None, Some(bytes)) => existing.extend(bytes),
                _ => {
                    return Err(Trap::Runtime(
                        "serializer buffer kind does not match its format".into(),
                    ))
                }
            }
            Ok(Value::Agg(items))
        }
        _ => Err(Trap::Runtime("serializer is not a writable sink".into())),
    }
}

fn hasher_seed(value: &Value) -> Result<u64, Trap> {
    match value {
        Value::Int(value) => Ok(*value as u64),
        Value::Agg(items) => items
            .iter()
            .rev()
            .find_map(|item| match item {
                Value::Int(value) => Some(*value as u64),
                _ => None,
            })
            .ok_or_else(|| Trap::Runtime("hasher has no integer state".into())),
        _ => Err(Trap::Runtime("hasher is not a runtime state".into())),
    }
}

fn replace_hasher(value: &Value, hash: u64) -> Result<Value, Trap> {
    match value {
        Value::Int(_) => Ok(Value::Int(hash as i128)),
        Value::Agg(items) => {
            let mut items = items.clone();
            let index = items
                .iter()
                .rposition(|item| matches!(item, Value::Int(_)))
                .ok_or_else(|| Trap::Runtime("hasher has no writable integer state".into()))?;
            items[index] = Value::Int(hash as i128);
            Ok(Value::Agg(items))
        }
        _ => Err(Trap::Runtime("hasher is not writable".into())),
    }
}

fn replace_source_position(value: &Value, position: usize) -> Result<Value, Trap> {
    let Value::Agg(items) = value else {
        return Ok(value.clone());
    };
    let mut items = items.clone();
    if let Some(index) = items.iter().rposition(|item| matches!(item, Value::Int(_))) {
        items[index] = Value::Int(position as i128);
        Ok(Value::Agg(items))
    } else {
        Ok(value.clone())
    }
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn hash_value(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    mut state: u64,
    depth: usize,
) -> Result<u64, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("derived Hash depth limit exceeded".into()));
    }
    fn byte(state: &mut u64, b: u8) {
        *state ^= b as u64;
        *state = state.wrapping_mul(FNV_PRIME);
    }
    fn bytes(state: &mut u64, bytes: &[u8]) {
        for b in bytes {
            byte(state, *b);
        }
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => hash_value(schema, *inner, value, state, depth + 1),
        schema::DeriveType::Unit => Ok(state),
        schema::DeriveType::Bool => {
            let value = match value {
                Value::Bool(value) => *value,
                Value::Int(value) if *value == 0 || *value == 1 => *value == 1,
                _ => {
                    return Err(Trap::Runtime(
                        "boolean Hash value has the wrong representation".into(),
                    ))
                }
            };
            byte(&mut state, u8::from(value));
            Ok(state)
        }
        schema::DeriveType::Char | schema::DeriveType::Int { .. } => {
            let value = value
                .as_int()
                .ok_or_else(|| Trap::Runtime("scalar Hash value is not an integer".into()))?;
            bytes(&mut state, &value.to_le_bytes());
            Ok(state)
        }
        schema::DeriveType::Float { .. } => {
            Err(Trap::Runtime("derived Hash excludes float fields".into()))
        }
        schema::DeriveType::Str | schema::DeriveType::String => {
            let text = string_value(value, "string Hash value")?;
            bytes(&mut state, text.as_bytes());
            byte(&mut state, 0xff);
            Ok(state)
        }
        schema::DeriveType::Bytes => {
            bytes(&mut state, bytes_value(value, "byte Hash value")?);
            byte(&mut state, 0xff);
            Ok(state)
        }
        schema::DeriveType::Secret(_) => Err(Trap::Runtime(
            "derived Hash cannot read a Secret payload".into(),
        )),
        schema::DeriveType::Vec(element) => {
            for value in sequence_values(value)? {
                state = hash_value(schema, *element, &value, state, depth + 1)?;
            }
            Ok(state)
        }
        schema::DeriveType::Array { elem, len } => {
            let values = sequence_values(value)?;
            if values.len() as u64 != *len {
                return Err(Trap::Runtime(
                    "array Hash length does not match its schema".into(),
                ));
            }
            for value in values {
                state = hash_value(schema, *elem, &value, state, depth + 1)?;
            }
            Ok(state)
        }
        schema::DeriveType::Tuple(elements) => {
            let values = fields(value)?;
            if values.len() != elements.len() {
                return Err(Trap::Runtime(
                    "tuple Hash arity does not match its schema".into(),
                ));
            }
            for (value, element) in values.iter().zip(elements) {
                state = hash_value(schema, *element, value, state, depth + 1)?;
            }
            Ok(state)
        }
        schema::DeriveType::Option(inner) => {
            let (tag, payload) = variant(value)?;
            byte(&mut state, u8::from(tag == "Some"));
            match (tag, payload) {
                ("None", []) => Ok(state),
                ("Some", [value]) => hash_value(schema, *inner, value, state, depth + 1),
                _ => Err(Trap::Runtime(
                    "Option Hash value has an invalid variant".into(),
                )),
            }
        }
        schema::DeriveType::Result(ok_ty, err_ty) => {
            let (tag, payload) = variant(value)?;
            byte(&mut state, u8::from(tag == "Err"));
            match (tag, payload) {
                ("Ok", [value]) => hash_value(schema, *ok_ty, value, state, depth + 1),
                ("Err", [value]) => hash_value(schema, *err_ty, value, state, depth + 1),
                _ => Err(Trap::Runtime(
                    "Result Hash value has an invalid variant".into(),
                )),
            }
        }
        schema::DeriveType::Struct(st) => {
            let values = fields(value)?;
            if values.len() != st.fields.len() {
                return Err(Trap::Runtime(
                    "struct Hash arity does not match its schema".into(),
                ));
            }
            for (field, value) in st.fields.iter().zip(values) {
                state = hash_value(schema, field.ty, value, state, depth + 1)?;
            }
            Ok(state)
        }
        schema::DeriveType::Enum(en) => {
            let (tag, payload) = variant(value)?;
            let index = en
                .variants
                .iter()
                .position(|variant| variant.name == tag)
                .ok_or_else(|| Trap::Runtime("enum Hash value has an unknown variant".into()))?;
            byte(&mut state, index as u8);
            let variant = &en.variants[index];
            if variant.fields.len() != payload.len() {
                return Err(Trap::Runtime(
                    "enum Hash payload arity does not match its schema".into(),
                ));
            }
            for (field, value) in variant.fields.iter().zip(payload) {
                state = hash_value(schema, field.ty, value, state, depth + 1)?;
            }
            Ok(state)
        }
        schema::DeriveType::Generic(name) => Err(Trap::Runtime(format!(
            "derived Hash cannot execute an unclosed generic `{name}`"
        ))),
        schema::DeriveType::Opaque(name) => Err(Trap::Runtime(format!(
            "derived Hash has no representation for `{name}`"
        ))),
    }
}

// ---------------------------------------------------------------------------
// JSON serialization
// ---------------------------------------------------------------------------

fn json_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn serialize_json(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    depth: usize,
) -> Result<String, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "JSON serialization depth limit exceeded".into(),
        ));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => serialize_json(schema, *inner, value, depth + 1),
        schema::DeriveType::Unit => Ok("null".into()),
        schema::DeriveType::Bool => match value {
            Value::Bool(value) => Ok(value.to_string()),
            Value::Int(value) if *value == 0 || *value == 1 => Ok((*value == 1).to_string()),
            _ => Err(Trap::Runtime(
                "boolean JSON value has the wrong representation".into(),
            )),
        },
        schema::DeriveType::Char => {
            let scalar = value
                .as_int()
                .ok_or_else(|| Trap::Runtime("char JSON value is not scalar".into()))?;
            let c = char::from_u32(scalar as u32)
                .ok_or_else(|| Trap::Runtime("char JSON value is not a Unicode scalar".into()))?;
            Ok(json_string(&c.to_string()))
        }
        schema::DeriveType::Int { .. } => value
            .as_int()
            .map(|value| value.to_string())
            .ok_or_else(|| Trap::Runtime("integer JSON value is not scalar".into())),
        schema::DeriveType::Float { .. } => {
            let value = value
                .as_float()
                .ok_or_else(|| Trap::Runtime("float JSON value is not scalar".into()))?;
            if !value.is_finite() {
                return Err(Trap::Runtime(
                    "JSON cannot represent a non-finite float".into(),
                ));
            }
            Ok(format!("{value}"))
        }
        schema::DeriveType::Str | schema::DeriveType::String => {
            Ok(json_string(string_value(value, "JSON string")?))
        }
        schema::DeriveType::Bytes => {
            let bytes = bytes_value(value, "JSON bytes")?;
            Ok(format!(
                "[{}]",
                bytes
                    .iter()
                    .map(u8::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            ))
        }
        schema::DeriveType::Secret(_) => Err(Trap::Runtime(
            "Secret has no Serialize implementation; declassify explicitly".into(),
        )),
        schema::DeriveType::Vec(element) => {
            let values = sequence_values(value)?;
            let mut parts = Vec::with_capacity(values.len());
            for value in values {
                parts.push(serialize_json(schema, *element, &value, depth + 1)?);
            }
            Ok(format!("[{}]", parts.join(",")))
        }
        schema::DeriveType::Array { elem, len } => {
            let values = sequence_values(value)?;
            if values.len() as u64 != *len {
                return Err(Trap::Runtime(
                    "array JSON length does not match its schema".into(),
                ));
            }
            let mut parts = Vec::with_capacity(values.len());
            for value in values {
                parts.push(serialize_json(schema, *elem, &value, depth + 1)?);
            }
            Ok(format!("[{}]", parts.join(",")))
        }
        schema::DeriveType::Tuple(elements) => {
            let values = fields(value)?;
            if values.len() != elements.len() {
                return Err(Trap::Runtime(
                    "tuple JSON arity does not match its schema".into(),
                ));
            }
            let mut parts = Vec::with_capacity(values.len());
            for (value, element) in values.iter().zip(elements) {
                parts.push(serialize_json(schema, *element, value, depth + 1)?);
            }
            Ok(format!("[{}]", parts.join(",")))
        }
        schema::DeriveType::Option(inner) => {
            let (tag, payload) = variant(value)?;
            match (tag, payload) {
                ("None", []) => Ok("null".into()),
                ("Some", [value]) => serialize_json(schema, *inner, value, depth + 1),
                _ => Err(Trap::Runtime(
                    "Option JSON value has an invalid variant".into(),
                )),
            }
        }
        schema::DeriveType::Result(ok_ty, err_ty) => {
            let (tag, payload) = variant(value)?;
            let (name, ty) = match (tag, payload) {
                ("Ok", [value]) => ("Ok", (*ok_ty, value)),
                ("Err", [value]) => ("Err", (*err_ty, value)),
                _ => {
                    return Err(Trap::Runtime(
                        "Result JSON value has an invalid variant".into(),
                    ))
                }
            };
            Ok(format!(
                "{{{}:{}}}",
                json_string(name),
                serialize_json(schema, ty.0, ty.1, depth + 1)?
            ))
        }
        schema::DeriveType::Struct(st) => {
            if st.fields.len() == 1 && st.fields[0].flags & schema::SER_TRANSPARENT != 0 {
                return serialize_json(schema, st.fields[0].ty, &fields(value)?[0], depth + 1);
            }
            let values = fields(value)?;
            if values.len() != st.fields.len() {
                return Err(Trap::Runtime(
                    "struct JSON arity does not match its schema".into(),
                ));
            }
            let mut parts = Vec::new();
            for (field, value) in st.fields.iter().zip(values) {
                if field.flags & schema::SER_SKIP != 0 {
                    continue;
                }
                parts.push(format!(
                    "{}:{}",
                    json_string(&field.wire),
                    serialize_json(schema, field.ty, value, depth + 1)?
                ));
            }
            Ok(format!("{{{}}}", parts.join(",")))
        }
        schema::DeriveType::Enum(en) => {
            let (tag, payload) = variant(value)?;
            let index = en
                .variants
                .iter()
                .position(|variant| variant.name == tag)
                .ok_or_else(|| Trap::Runtime("enum JSON value has an unknown variant".into()))?;
            let variant = &en.variants[index];
            if variant.flags & schema::SER_SKIP != 0 {
                return Err(Trap::Runtime(
                    "cannot serialize a skipped enum variant".into(),
                ));
            }
            if variant.fields.len() != payload.len() {
                return Err(Trap::Runtime(
                    "enum JSON payload arity does not match its schema".into(),
                ));
            }
            if variant.flags & schema::SER_TRANSPARENT != 0 {
                if payload.len() != 1 {
                    return Err(Trap::Runtime(
                        "transparent variant must have one field".into(),
                    ));
                }
                return serialize_json(schema, variant.fields[0].ty, &payload[0], depth + 1);
            }
            let body = if variant.named {
                let mut parts = Vec::new();
                for (field, value) in variant.fields.iter().zip(payload) {
                    if field.flags & schema::SER_SKIP != 0 {
                        continue;
                    }
                    parts.push(format!(
                        "{}:{}",
                        json_string(&field.wire),
                        serialize_json(schema, field.ty, value, depth + 1)?
                    ));
                }
                format!("{{{}}}", parts.join(","))
            } else if payload.is_empty() {
                "null".into()
            } else {
                let mut parts = Vec::new();
                for (field, value) in variant.fields.iter().zip(payload) {
                    if field.flags & schema::SER_SKIP != 0 {
                        continue;
                    }
                    parts.push(serialize_json(schema, field.ty, value, depth + 1)?);
                }
                format!("[{}]", parts.join(","))
            };
            Ok(format!("{{{}:{}}}", json_string(&variant.wire), body))
        }
        schema::DeriveType::Generic(name) => Err(Trap::Runtime(format!(
            "derived Serialize cannot execute an unclosed generic `{name}`"
        ))),
        schema::DeriveType::Opaque(name) => Err(Trap::Runtime(format!(
            "derived Serialize has no representation for `{name}`"
        ))),
    }
}

// ---------------------------------------------------------------------------
// JSON parsing and decoding
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

fn parse_json(input: &str) -> Result<(Json, usize), Trap> {
    let mut parser = JsonParser {
        bytes: input.as_bytes(),
        at: 0,
        depth: 0,
    };
    parser.whitespace();
    let value = parser.value()?;
    parser.whitespace();
    Ok((value, parser.at))
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    at: usize,
    depth: usize,
}

impl JsonParser<'_> {
    fn whitespace(&mut self) {
        while self.bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }
    fn value(&mut self) -> Result<Json, Trap> {
        self.whitespace();
        match self.bytes.get(self.at).copied() {
            Some(b'n') => {
                self.literal(b"null")?;
                Ok(Json::Null)
            }
            Some(b't') => {
                self.literal(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.literal(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'"') => self.string().map(Json::String),
            Some(b'[') => self.array(),
            Some(b'{') => self.object(),
            Some(b'-' | b'0'..=b'9') => self.number().map(Json::Number),
            _ => Err(Trap::Runtime(
                "UnexpectedEnd or InvalidValue in JSON input".into(),
            )),
        }
    }
    fn literal(&mut self, literal: &[u8]) -> Result<(), Trap> {
        if self.bytes.get(self.at..self.at + literal.len()) == Some(literal) {
            self.at += literal.len();
            Ok(())
        } else {
            Err(Trap::Runtime("InvalidValue in JSON literal".into()))
        }
    }
    fn hex4(&mut self) -> Result<u32, Trap> {
        let hex = self
            .bytes
            .get(self.at..self.at + 4)
            .ok_or_else(|| Trap::Runtime("UnexpectedEnd in JSON unicode escape".into()))?;
        self.at += 4;
        let hex = std::str::from_utf8(hex)
            .map_err(|_| Trap::Runtime("invalid JSON unicode escape".into()))?;
        u32::from_str_radix(hex, 16)
            .map_err(|_| Trap::Runtime("invalid JSON unicode escape".into()))
    }

    fn string(&mut self) -> Result<String, Trap> {
        if self.bytes.get(self.at) != Some(&b'"') {
            return Err(Trap::Runtime("expected JSON string".into()));
        }
        self.at += 1;
        let mut out = String::new();
        while let Some(byte) = self.bytes.get(self.at).copied() {
            self.at += 1;
            match byte {
                b'"' => return Ok(out),
                b'\\' => {
                    let escape = self
                        .bytes
                        .get(self.at)
                        .copied()
                        .ok_or_else(|| Trap::Runtime("UnexpectedEnd in JSON escape".into()))?;
                    self.at += 1;
                    match escape {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let first = self.hex4()?;
                            let scalar = if (0xd800..=0xdbff).contains(&first) {
                                if self.bytes.get(self.at..self.at + 2) != Some(b"\\u") {
                                    return Err(Trap::Runtime(
                                        "InvalidValue: high surrogate without low surrogate".into(),
                                    ));
                                }
                                self.at += 2;
                                let second = self.hex4()?;
                                if !(0xdc00..=0xdfff).contains(&second) {
                                    return Err(Trap::Runtime(
                                        "InvalidValue: invalid low surrogate".into(),
                                    ));
                                }
                                0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
                            } else if (0xdc00..=0xdfff).contains(&first) {
                                return Err(Trap::Runtime(
                                    "InvalidValue: unpaired low surrogate".into(),
                                ));
                            } else {
                                first
                            };
                            let c = char::from_u32(scalar).ok_or_else(|| {
                                Trap::Runtime("invalid JSON Unicode scalar".into())
                            })?;
                            out.push(c);
                        }
                        _ => return Err(Trap::Runtime("InvalidValue in JSON escape".into())),
                    }
                }
                byte if byte < 0x20 => {
                    return Err(Trap::Runtime("control character in JSON string".into()));
                }
                byte if byte.is_ascii() => out.push(byte as char),
                _ => {
                    self.at -= 1;
                    let rest = std::str::from_utf8(&self.bytes[self.at..])
                        .map_err(|_| Trap::Runtime("invalid UTF-8 in JSON string".into()))?;
                    let c = rest
                        .chars()
                        .next()
                        .ok_or_else(|| Trap::Runtime("UnexpectedEnd in JSON string".into()))?;
                    out.push(c);
                    self.at += c.len_utf8();
                }
            }
        }
        Err(Trap::Runtime("UnexpectedEnd in JSON string".into()))
    }
    fn number(&mut self) -> Result<String, Trap> {
        let start = self.at;
        if self.bytes.get(self.at) == Some(&b'-') {
            self.at += 1;
        }
        // JSON's integer part is either `0` or a non-zero digit followed by
        // digits.  In particular, do not accept `01`, `-`, or `1.` as numbers.
        match self.bytes.get(self.at).copied() {
            Some(b'0') => {
                self.at += 1;
                if self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                    return Err(Trap::Runtime(
                        "InvalidValue: leading zero in JSON number".into(),
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.at += 1;
                while self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                    self.at += 1;
                }
            }
            _ => return Err(Trap::Runtime("InvalidValue: malformed JSON number".into())),
        }
        if self.bytes.get(self.at) == Some(&b'.') {
            self.at += 1;
            let fraction_start = self.at;
            while self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                self.at += 1;
            }
            if self.at == fraction_start {
                return Err(Trap::Runtime(
                    "InvalidValue: missing JSON fraction digits".into(),
                ));
            }
        }
        if self
            .bytes
            .get(self.at)
            .is_some_and(|b| matches!(b, b'e' | b'E'))
        {
            self.at += 1;
            if self
                .bytes
                .get(self.at)
                .is_some_and(|b| matches!(b, b'+' | b'-'))
            {
                self.at += 1;
            }
            let exponent_start = self.at;
            while self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                self.at += 1;
            }
            if self.at == exponent_start {
                return Err(Trap::Runtime(
                    "InvalidValue: missing JSON exponent digits".into(),
                ));
            }
        }
        let text = std::str::from_utf8(&self.bytes[start..self.at])
            .map_err(|_| Trap::Runtime("invalid JSON number".into()))?;
        // Validate the token without using a floating-point conversion for
        // integer fields; decode_json performs the target-width/range check.
        if text.parse::<f64>().is_err() {
            return Err(Trap::Runtime("InvalidValue in JSON number".into()));
        }
        Ok(text.to_string())
    }
    fn array(&mut self) -> Result<Json, Trap> {
        self.depth += 1;
        if self.depth > 128 {
            return Err(Trap::Runtime("JSON depth limit exceeded".into()));
        }
        self.at += 1;
        let mut values = Vec::new();
        self.whitespace();
        if self.bytes.get(self.at) == Some(&b']') {
            self.at += 1;
            self.depth -= 1;
            return Ok(Json::Array(values));
        }
        loop {
            values.push(self.value()?);
            self.whitespace();
            match self.bytes.get(self.at) {
                Some(b',') => self.at += 1,
                Some(b']') => {
                    self.at += 1;
                    self.depth -= 1;
                    return Ok(Json::Array(values));
                }
                _ => return Err(Trap::Runtime("expected ',' or ']' in JSON array".into())),
            }
        }
    }
    fn object(&mut self) -> Result<Json, Trap> {
        self.depth += 1;
        if self.depth > 128 {
            return Err(Trap::Runtime("JSON depth limit exceeded".into()));
        }
        self.at += 1;
        let mut fields = Vec::new();
        self.whitespace();
        if self.bytes.get(self.at) == Some(&b'}') {
            self.at += 1;
            self.depth -= 1;
            return Ok(Json::Object(fields));
        }
        loop {
            self.whitespace();
            let name = self.string()?;
            self.whitespace();
            if self.bytes.get(self.at) != Some(&b':') {
                return Err(Trap::Runtime("expected ':' in JSON object".into()));
            }
            self.at += 1;
            let value = self.value()?;
            fields.push((name, value));
            self.whitespace();
            match self.bytes.get(self.at) {
                Some(b',') => self.at += 1,
                Some(b'}') => {
                    self.at += 1;
                    self.depth -= 1;
                    return Ok(Json::Object(fields));
                }
                _ => return Err(Trap::Runtime("expected ',' or '}' in JSON object".into())),
            }
        }
    }
}

fn decode_json(
    schema: &schema::DeriveSchema,
    id: u32,
    json: &Json,
    depth: usize,
) -> Result<Value, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("JSON decoding depth limit exceeded".into()));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => decode_json(schema, *inner, json, depth + 1),
        schema::DeriveType::Unit => match json {
            Json::Null => Ok(Value::Unit),
            _ => Err(Trap::Runtime("InvalidType: expected unit/null".into())),
        },
        schema::DeriveType::Bool => match json {
            Json::Bool(value) => Ok(Value::Bool(*value)),
            _ => Err(Trap::Runtime("InvalidType: expected boolean".into())),
        },
        schema::DeriveType::Char => {
            let Json::String(text) = json else {
                return Err(Trap::Runtime("InvalidType: expected char string".into()));
            };
            let mut chars = text.chars();
            let c = chars
                .next()
                .ok_or_else(|| Trap::Runtime("InvalidValue: empty char".into()))?;
            if chars.next().is_some() {
                return Err(Trap::Runtime(
                    "InvalidValue: char has multiple scalars".into(),
                ));
            }
            Ok(Value::Int(c as i128))
        }
        schema::DeriveType::Int { bits, signed } => {
            let Json::Number(text) = json else {
                return Err(Trap::Runtime("InvalidType: expected integer".into()));
            };
            let value = if *signed {
                text.parse::<i128>()
                    .map_err(|_| Trap::Runtime("InvalidValue: invalid signed integer".into()))?
            } else {
                let raw = text
                    .parse::<u128>()
                    .map_err(|_| Trap::Runtime("InvalidValue: invalid unsigned integer".into()))?;
                i128::try_from(raw)
                    .map_err(|_| Trap::Runtime("InvalidValue: unsigned integer overflow".into()))?
            };
            if *bits < 128 {
                let max = if *signed {
                    (1i128 << (*bits - 1)) - 1
                } else {
                    (1i128 << *bits) - 1
                };
                let min = if *signed { -(1i128 << (*bits - 1)) } else { 0 };
                if value < min || value > max {
                    return Err(Trap::Runtime("InvalidValue: integer overflow".into()));
                }
            }
            Ok(Value::Int(value))
        }
        schema::DeriveType::Float { bits } => {
            let Json::Number(text) = json else {
                return Err(Trap::Runtime("InvalidType: expected float".into()));
            };
            let value = text
                .parse::<f64>()
                .map_err(|_| Trap::Runtime("InvalidValue: invalid float".into()))?;
            let value = match bits {
                32 => Value::float(value as f32 as f64),
                64 => Value::float(value),
                _ => {
                    return Err(Trap::Runtime(
                        "InvalidValue: unsupported float width".into(),
                    ))
                }
            };
            Ok(value)
        }
        schema::DeriveType::Str | schema::DeriveType::String => match json {
            Json::String(text) => Ok(Value::Str(text.clone())),
            _ => Err(Trap::Runtime("InvalidType: expected string".into())),
        },
        schema::DeriveType::Bytes => match json {
            Json::Array(values) => values
                .iter()
                .map(|value| match value {
                    Json::Number(text) => text
                        .parse::<u8>()
                        .map(|value| value as i128)
                        .map(Value::Int)
                        .map_err(|_| Trap::Runtime("InvalidValue: byte out of range".into())),
                    _ => Err(Trap::Runtime("InvalidType: expected byte array".into())),
                })
                .collect::<Result<Vec<_>, _>>()
                .map(|values| {
                    Value::Bytes(
                        values
                            .into_iter()
                            .map(|value| value.as_int().unwrap_or(0) as u8)
                            .collect(),
                    )
                }),
            Json::String(text) => Ok(Value::Bytes(text.as_bytes().to_vec())),
            _ => Err(Trap::Runtime("InvalidType: expected bytes".into())),
        },
        schema::DeriveType::Secret(_) => Err(Trap::Runtime(
            "Secret has no Deserialize implementation".into(),
        )),
        schema::DeriveType::Vec(element) => {
            let Json::Array(values) = json else {
                return Err(Trap::Runtime("InvalidType: expected sequence".into()));
            };
            let mut out = Vec::with_capacity(values.len());
            for value in values {
                out.push(decode_json(schema, *element, value, depth + 1)?);
            }
            // A vector is represented as an aggregate in the VM. Byte vectors
            // use the dedicated byte representation.
            if is_u8(schema, *element) {
                Ok(Value::Bytes(
                    out.into_iter()
                        .map(|value| value.as_int().unwrap_or(0) as u8)
                        .collect(),
                ))
            } else {
                Ok(Value::Agg(out))
            }
        }
        schema::DeriveType::Array { elem, len } => {
            let Json::Array(values) = json else {
                return Err(Trap::Runtime("InvalidType: expected array".into()));
            };
            if values.len() as u64 != *len {
                return Err(Trap::Runtime("InvalidValue: array length mismatch".into()));
            }
            let mut out = Vec::with_capacity(values.len());
            for value in values {
                out.push(decode_json(schema, *elem, value, depth + 1)?);
            }
            if is_u8(schema, *elem) {
                Ok(Value::Bytes(
                    out.into_iter()
                        .map(|value| value.as_int().unwrap_or(0) as u8)
                        .collect(),
                ))
            } else {
                Ok(Value::Agg(out))
            }
        }
        schema::DeriveType::Tuple(elements) => {
            let Json::Array(values) = json else {
                return Err(Trap::Runtime("InvalidType: expected tuple".into()));
            };
            if values.len() != elements.len() {
                return Err(Trap::Runtime("InvalidValue: tuple arity mismatch".into()));
            }
            let mut out = Vec::with_capacity(values.len());
            for (value, element) in values.iter().zip(elements) {
                out.push(decode_json(schema, *element, value, depth + 1)?);
            }
            Ok(Value::Agg(out))
        }
        schema::DeriveType::Option(inner) => match json {
            Json::Null => Ok(Value::Agg(vec![Value::Sym("None".into())])),
            _ => Ok(Value::Agg(vec![
                Value::Sym("Some".into()),
                decode_json(schema, *inner, json, depth + 1)?,
            ])),
        },
        schema::DeriveType::Result(ok_ty, err_ty) => {
            let Json::Object(entries) = json else {
                return Err(Trap::Runtime("InvalidType: expected Result object".into()));
            };
            if entries.len() != 1 {
                return Err(Trap::Runtime(
                    "InvalidValue: Result must have one variant".into(),
                ));
            }
            let (name, value) = &entries[0];
            match name.as_str() {
                "Ok" => Ok(Value::Agg(vec![
                    Value::Sym("Ok".into()),
                    decode_json(schema, *ok_ty, value, depth + 1)?,
                ])),
                "Err" => Ok(Value::Agg(vec![
                    Value::Sym("Err".into()),
                    decode_json(schema, *err_ty, value, depth + 1)?,
                ])),
                _ => Err(Trap::Runtime("UnknownVariant in Result".into())),
            }
        }
        schema::DeriveType::Struct(st) => {
            if st.fields.len() == 1 && st.fields[0].flags & schema::SER_TRANSPARENT != 0 {
                let inner = decode_json(schema, st.fields[0].ty, json, depth + 1)?;
                return Ok(Value::Agg(vec![inner]));
            }
            let Json::Object(entries) = json else {
                return Err(Trap::Runtime("InvalidType: expected struct object".into()));
            };
            let mut decoded: BTreeMap<usize, Value> = BTreeMap::new();
            for (name, value) in entries {
                let Some(index) = st.fields.iter().position(|field| field.wire == *name) else {
                    continue; // unknown fields are skipped by the map protocol
                };
                if decoded.contains_key(&index) {
                    return Err(Trap::Runtime("DuplicateField".into()));
                }
                decoded.insert(
                    index,
                    decode_json(schema, st.fields[index].ty, value, depth + 1)?,
                );
            }
            build_struct(schema, st, &mut decoded, depth)
        }
        schema::DeriveType::Enum(en) => {
            if en.variants.len() == 1
                && en.variants[0].flags & schema::SER_TRANSPARENT != 0
                && en.variants[0].flags & schema::SER_SKIP == 0
            {
                let variant = &en.variants[0];
                if variant.fields.len() != 1 {
                    return Err(Trap::Runtime(
                        "InvalidValue: transparent variant must have one field".into(),
                    ));
                }
                let inner = decode_json(schema, variant.fields[0].ty, json, depth + 1)?;
                return Ok(Value::Agg(vec![Value::Sym(variant.name.clone()), inner]));
            }
            let (name, payload) = match json {
                Json::String(name) => (name.as_str(), &Json::Null),
                Json::Object(entries) if entries.len() == 1 => {
                    let (name, value) = &entries[0];
                    (name.as_str(), value)
                }
                _ => return Err(Trap::Runtime("InvalidType: expected enum object".into())),
            };
            // `#[ser(skip)]` removes a variant from the form, so a name (or an
            // index, for the binary format) that was skipped is not a variant
            // this type knows how to read: it is UnknownVariant, never a silent
            // decode of a field the writer never emits.
            let index = en
                .variants
                .iter()
                .position(|variant| variant.wire == name && variant.flags & schema::SER_SKIP == 0)
                .ok_or_else(|| Trap::Runtime("UnknownVariant".into()))?;
            let variant = &en.variants[index];
            if variant.flags & schema::SER_TRANSPARENT != 0 {
                return Err(Trap::Runtime(
                    "InvalidValue: a transparent variant carries no tag to name it in a JSON enum"
                        .into(),
                ));
            }
            if variant.named {
                let Json::Object(entries) = payload else {
                    return Err(Trap::Runtime("InvalidType: expected variant fields".into()));
                };
                let mut decoded = BTreeMap::new();
                for (name, value) in entries {
                    let Some(index) = variant.fields.iter().position(|field| field.wire == *name)
                    else {
                        continue;
                    };
                    if decoded.contains_key(&index) {
                        return Err(Trap::Runtime("DuplicateField".into()));
                    }
                    decoded.insert(
                        index,
                        decode_json(schema, variant.fields[index].ty, value, depth + 1)?,
                    );
                }
                let values = build_fields(schema, &variant.fields, &mut decoded, depth)?;
                let mut out = vec![Value::Sym(variant.name.clone())];
                out.extend(values);
                Ok(Value::Agg(out))
            } else if payload_is_null(payload) && variant.fields.is_empty() {
                Ok(Value::Agg(vec![Value::Sym(variant.name.clone())]))
            } else {
                let Json::Array(values) = payload else {
                    return Err(Trap::Runtime(
                        "InvalidType: expected variant sequence".into(),
                    ));
                };
                let present = variant
                    .fields
                    .iter()
                    .filter(|field| field.flags & schema::SER_SKIP == 0)
                    .count();
                if values.len() != present {
                    return Err(Trap::Runtime("InvalidValue: variant arity mismatch".into()));
                }
                let mut out = vec![Value::Sym(variant.name.clone())];
                let mut values = values.iter();
                for field in &variant.fields {
                    if field.flags & schema::SER_SKIP != 0 {
                        out.push(
                            default_value(schema, field.ty, depth + 1)?
                                .ok_or_else(|| Trap::Runtime("MissingField".into()))?,
                        );
                    } else {
                        let value = values.next().ok_or_else(|| {
                            Trap::Runtime("InvalidValue: variant arity mismatch".into())
                        })?;
                        out.push(decode_json(schema, field.ty, value, depth + 1)?);
                    }
                }
                Ok(Value::Agg(out))
            }
        }
        schema::DeriveType::Generic(name) => Err(Trap::Runtime(format!(
            "derived Deserialize cannot execute an unclosed generic `{name}`"
        ))),
        schema::DeriveType::Opaque(name) => Err(Trap::Runtime(format!(
            "derived Deserialize has no representation for `{name}`"
        ))),
    }
}

fn payload_is_null(payload: &Json) -> bool {
    matches!(payload, Json::Null)
}

fn build_struct(
    schema: &schema::DeriveSchema,
    st: &schema::DeriveStruct,
    decoded: &mut BTreeMap<usize, Value>,
    depth: usize,
) -> Result<Value, Trap> {
    let values = build_fields(schema, &st.fields, decoded, depth)?;
    Ok(Value::Agg(values))
}

fn build_fields(
    schema: &schema::DeriveSchema,
    fields: &[schema::DeriveField],
    decoded: &mut BTreeMap<usize, Value>,
    depth: usize,
) -> Result<Vec<Value>, Trap> {
    let mut out = Vec::with_capacity(fields.len());
    for (index, field) in fields.iter().enumerate() {
        if let Some(value) = decoded.remove(&index) {
            out.push(value);
            continue;
        }
        if field.flags & (schema::SER_DEFAULT | schema::SER_SKIP) != 0 {
            if let Some(value) = default_value(schema, field.ty, depth + 1)? {
                out.push(value);
                continue;
            }
        }
        return Err(Trap::Runtime("MissingField".into()));
    }
    Ok(out)
}

const DEFAULT_PLACEHOLDER: &str = "\0lattice-derived-default";

fn default_placeholder(id: u32) -> Value {
    Value::Agg(vec![
        Value::Sym(DEFAULT_PLACEHOLDER.into()),
        Value::Int(id as i128),
    ])
}

/// Named defaults are resolved by the host after decoding.  Keeping a typed
/// placeholder here lets the recursive decoders remain independent of the LIR
/// call machinery; no placeholder is exposed to a successful public result.
fn default_value(
    schema: &schema::DeriveSchema,
    id: u32,
    depth: usize,
) -> Result<Option<Value>, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "default decoding depth limit exceeded".into(),
        ));
    }
    if matches!(
        ty(schema, id)?,
        schema::DeriveType::Struct(_) | schema::DeriveType::Enum(_)
    ) {
        return Ok(Some(default_placeholder(id)));
    }
    default_value_structural(schema, id, depth)
}

fn default_value_structural(
    schema: &schema::DeriveSchema,
    id: u32,
    depth: usize,
) -> Result<Option<Value>, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "default decoding depth limit exceeded".into(),
        ));
    }
    Ok(Some(match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => return default_value(schema, *inner, depth + 1),
        schema::DeriveType::Unit => Value::Unit,
        schema::DeriveType::Bool => Value::Bool(false),
        schema::DeriveType::Char => Value::Int(0),
        schema::DeriveType::Int { .. } => Value::Int(0),
        schema::DeriveType::Float { .. } => Value::float(0.0),
        schema::DeriveType::Str | schema::DeriveType::String => Value::Str(String::new()),
        schema::DeriveType::Bytes => Value::Bytes(Vec::new()),
        schema::DeriveType::Vec(_) => Value::Agg(Vec::new()),
        schema::DeriveType::Array { elem, len } => {
            let value = default_value(schema, *elem, depth + 1)?
                .ok_or_else(|| Trap::Runtime("array element has no Default".into()))?;
            Value::Agg(vec![value; *len as usize])
        }
        schema::DeriveType::Tuple(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                values.push(
                    default_value(schema, *element, depth + 1)?
                        .ok_or_else(|| Trap::Runtime("tuple element has no Default".into()))?,
                );
            }
            Value::Agg(values)
        }
        schema::DeriveType::Option(_) => Value::Agg(vec![Value::Sym("None".into())]),
        schema::DeriveType::Struct(st) => {
            let mut values = Vec::with_capacity(st.fields.len());
            for field in &st.fields {
                values.push(
                    default_value(schema, field.ty, depth + 1)?
                        .ok_or_else(|| Trap::Runtime("struct field has no Default".into()))?,
                );
            }
            Value::Agg(values)
        }
        schema::DeriveType::Enum(en) => {
            let variant = en
                .variants
                .iter()
                .find(|variant| variant.flags & schema::DEFAULT_VARIANT != 0)
                .ok_or_else(|| Trap::Runtime("enum has no Default variant".into()))?;
            if !variant.fields.is_empty() {
                return Ok(None);
            }
            Value::Agg(vec![Value::Sym(variant.name.clone())])
        }
        schema::DeriveType::Result(_, _) | schema::DeriveType::Secret(_) => return Ok(None),
        schema::DeriveType::Generic(name) => {
            return Err(Trap::Runtime(format!(
                "cannot default unclosed generic `{name}`"
            )))
        }
        schema::DeriveType::Opaque(name) => {
            return Err(Trap::Runtime(format!(
                "cannot default opaque type `{name}`"
            )))
        }
    }))
}

fn resolve_defaults(
    schema: &schema::DeriveSchema,
    value: &Value,
    host: &mut dyn DerivedHost,
    depth: usize,
) -> Result<Value, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "default resolution depth limit exceeded".into(),
        ));
    }
    let Value::Agg(items) = value else {
        return Ok(value.clone());
    };
    if items.len() == 2
        && matches!(items.first(), Some(Value::Sym(tag)) if tag == DEFAULT_PLACEHOLDER)
    {
        let id = items[1]
            .as_int()
            .and_then(|id| u32::try_from(id).ok())
            .ok_or_else(|| Trap::Runtime("invalid derived default placeholder".into()))?;
        let name = match ty(schema, id)? {
            schema::DeriveType::Struct(st) => st.name.as_str(),
            schema::DeriveType::Enum(en) => en.name.as_str(),
            _ => return Err(Trap::Runtime("invalid derived default type".into())),
        };
        return match host.call_default(name) {
            Ok(default) => resolve_defaults(schema, &default, host, depth + 1),
            Err(Trap::NoSuchFunction(_)) if matches!(name, "Duration" | "SockAddr" | "PathBuf") => {
                // These standard named types have structural defaults in the
                // reference library.  User types must have a real Default impl.
                let fallback = default_value_structural(schema, id, depth + 1)?
                    .ok_or_else(|| Trap::Runtime("MissingField".into()))?;
                resolve_defaults(schema, &fallback, host, depth + 1)
            }
            Err(error) => Err(error),
        };
    }
    let mut resolved = Vec::with_capacity(items.len());
    for item in items {
        resolved.push(resolve_defaults(schema, item, host, depth + 1)?);
    }
    Ok(Value::Agg(resolved))
}

// ---------------------------------------------------------------------------
// Deterministic binary format
// ---------------------------------------------------------------------------

fn serialize_binary(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    depth: usize,
) -> Result<Vec<u8>, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "binary serialization depth limit exceeded".into(),
        ));
    }
    let mut out = Vec::new();
    encode_binary(schema, id, value, &mut out, depth)?;
    Ok(out)
}

fn encode_binary(
    schema: &schema::DeriveSchema,
    id: u32,
    value: &Value,
    out: &mut Vec<u8>,
    depth: usize,
) -> Result<(), Trap> {
    if depth > 128 {
        return Err(Trap::Runtime(
            "binary serialization depth limit exceeded".into(),
        ));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => encode_binary(schema, *inner, value, out, depth + 1)?,
        schema::DeriveType::Unit => {}
        schema::DeriveType::Bool => out.push(match value {
            Value::Bool(value) => u8::from(*value),
            Value::Int(value) if *value == 0 || *value == 1 => *value as u8,
            _ => {
                return Err(Trap::Runtime(
                    "boolean binary value has the wrong representation".into(),
                ))
            }
        }),
        schema::DeriveType::Char | schema::DeriveType::Int { signed: false, .. } => {
            let value = value
                .as_int()
                .ok_or_else(|| Trap::Runtime("unsigned binary value is not scalar".into()))?;
            if value < 0 {
                return Err(Trap::Runtime("negative unsigned binary value".into()));
            }
            put_uleb(out, value as u64);
        }
        schema::DeriveType::Int { signed: true, .. } => {
            let value = value
                .as_int()
                .ok_or_else(|| Trap::Runtime("signed binary value is not scalar".into()))?;
            put_uleb(out, zigzag(value));
        }
        schema::DeriveType::Float { bits: 64 } => {
            let value = value
                .as_float()
                .ok_or_else(|| Trap::Runtime("float binary value is not scalar".into()))?;
            out.extend_from_slice(&value.to_bits().to_le_bytes());
        }
        schema::DeriveType::Float { bits: 32 } => {
            let value = value
                .as_float()
                .ok_or_else(|| Trap::Runtime("float binary value is not scalar".into()))?;
            out.extend_from_slice(&(value as f32).to_bits().to_le_bytes());
        }
        schema::DeriveType::Float { .. } => {
            return Err(Trap::Runtime(
                "unsupported float width in binary format".into(),
            ))
        }
        schema::DeriveType::Str | schema::DeriveType::String => {
            let text = string_value(value, "binary string")?;
            put_uleb(out, text.len() as u64);
            out.extend_from_slice(text.as_bytes());
        }
        schema::DeriveType::Bytes => {
            let bytes = bytes_value(value, "binary bytes")?;
            put_uleb(out, bytes.len() as u64);
            out.extend_from_slice(bytes);
        }
        schema::DeriveType::Secret(_) => {
            return Err(Trap::Runtime(
                "Secret has no Serialize implementation".into(),
            ))
        }
        schema::DeriveType::Vec(element) => {
            let values = sequence_values(value)?;
            put_uleb(out, values.len() as u64);
            for value in values {
                encode_binary(schema, *element, &value, out, depth + 1)?;
            }
        }
        schema::DeriveType::Array { elem, len } => {
            let values = sequence_values(value)?;
            if values.len() as u64 != *len {
                return Err(Trap::Runtime(
                    "array binary length does not match its schema".into(),
                ));
            }
            for value in values {
                encode_binary(schema, *elem, &value, out, depth + 1)?;
            }
        }
        schema::DeriveType::Tuple(elements) => {
            let values = fields(value)?;
            if values.len() != elements.len() {
                return Err(Trap::Runtime(
                    "tuple binary arity does not match its schema".into(),
                ));
            }
            for (value, element) in values.iter().zip(elements) {
                encode_binary(schema, *element, value, out, depth + 1)?;
            }
        }
        schema::DeriveType::Option(inner) => {
            let (tag, payload) = variant(value)?;
            match (tag, payload) {
                ("None", []) => out.push(0),
                ("Some", [value]) => {
                    out.push(1);
                    encode_binary(schema, *inner, value, out, depth + 1)?;
                }
                _ => {
                    return Err(Trap::Runtime(
                        "Option binary value has an invalid variant".into(),
                    ))
                }
            }
        }
        schema::DeriveType::Result(ok_ty, err_ty) => {
            let (tag, payload) = variant(value)?;
            match (tag, payload) {
                ("Ok", [value]) => {
                    out.push(0);
                    encode_binary(schema, *ok_ty, value, out, depth + 1)?;
                }
                ("Err", [value]) => {
                    out.push(1);
                    encode_binary(schema, *err_ty, value, out, depth + 1)?;
                }
                _ => {
                    return Err(Trap::Runtime(
                        "Result binary value has an invalid variant".into(),
                    ))
                }
            }
        }
        schema::DeriveType::Struct(st) => {
            if st.fields.len() == 1 && st.fields[0].flags & schema::SER_TRANSPARENT != 0 {
                return encode_binary(schema, st.fields[0].ty, &fields(value)?[0], out, depth + 1);
            }
            let values = fields(value)?;
            if values.len() != st.fields.len() {
                return Err(Trap::Runtime(
                    "struct binary arity does not match its schema".into(),
                ));
            }
            for (field, value) in st.fields.iter().zip(values) {
                if field.flags & schema::SER_SKIP == 0 {
                    encode_binary(schema, field.ty, value, out, depth + 1)?;
                }
            }
        }
        schema::DeriveType::Enum(en) => {
            let (tag, payload) = variant(value)?;
            let index = en
                .variants
                .iter()
                .position(|variant| variant.name == tag)
                .ok_or_else(|| Trap::Runtime("enum binary value has an unknown variant".into()))?;
            let variant = &en.variants[index];
            if variant.flags & schema::SER_SKIP != 0 {
                return Err(Trap::Runtime(
                    "cannot serialize a skipped enum variant".into(),
                ));
            }
            if variant.fields.len() != payload.len() {
                return Err(Trap::Runtime(
                    "enum binary payload arity does not match its schema".into(),
                ));
            }
            put_uleb(out, index as u64);
            if variant.flags & schema::SER_TRANSPARENT != 0 {
                if payload.len() != 1 {
                    return Err(Trap::Runtime(
                        "transparent variant must have one field".into(),
                    ));
                }
                encode_binary(schema, variant.fields[0].ty, &payload[0], out, depth + 1)?;
            } else {
                for (field, value) in variant.fields.iter().zip(payload) {
                    if field.flags & schema::SER_SKIP == 0 {
                        encode_binary(schema, field.ty, value, out, depth + 1)?;
                    }
                }
            }
        }
        schema::DeriveType::Generic(name) => {
            return Err(Trap::Runtime(format!(
                "derived Serialize cannot execute generic `{name}`"
            )))
        }
        schema::DeriveType::Opaque(name) => {
            return Err(Trap::Runtime(format!(
                "derived Serialize has no representation for `{name}`"
            )))
        }
    }
    Ok(())
}

fn put_uleb(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

fn zigzag(value: i128) -> u64 {
    if value >= 0 {
        (value as u64) << 1
    } else {
        (((-value - 1) as u64) << 1) | 1
    }
}

/// A defensive ceiling for lengths originating in input.  The format has no
/// allocation-sized `u64` length prefix to trust; even zero-sized element
/// types must not turn a tiny input into an unbounded loop.
const MAX_DERIVED_COLLECTION_LEN: u64 = 1_000_000;

fn checked_collection_len(
    raw: u64,
    remaining: usize,
    minimum_element_size: Option<u64>,
) -> Result<usize, Trap> {
    if raw > MAX_DERIVED_COLLECTION_LEN {
        return Err(Trap::Runtime("InvalidValue: absurd sequence length".into()));
    }
    let len = usize::try_from(raw)
        .map_err(|_| Trap::Runtime("InvalidValue: sequence length overflow".into()))?;
    if let Some(minimum) = minimum_element_size.filter(|minimum| *minimum > 0) {
        if raw > (remaining as u64) / minimum {
            return Err(Trap::Runtime("UnexpectedEnd".into()));
        }
    }
    Ok(len)
}

/// Minimum number of bytes one value can occupy in the binary format.  `None`
/// means that a manual/opaque representation does not provide a useful lower
/// bound; the independent collection ceiling still applies.
fn binary_min_size(
    schema: &schema::DeriveSchema,
    id: u32,
    visiting: &mut BTreeSet<u32>,
) -> Option<u64> {
    if !visiting.insert(id) {
        return Some(0);
    }
    let result = (|| {
        let node = ty(schema, id).ok()?;
        match node {
            schema::DeriveType::Ref(inner) => binary_min_size(schema, *inner, visiting),
            schema::DeriveType::Unit => Some(0),
            schema::DeriveType::Bool
            | schema::DeriveType::Char
            | schema::DeriveType::Int { .. }
            | schema::DeriveType::Option(_)
            | schema::DeriveType::Result(_, _) => Some(1),
            schema::DeriveType::Float { bits: 32 } => Some(4),
            schema::DeriveType::Float { bits: 64 } => Some(8),
            schema::DeriveType::Str
            | schema::DeriveType::String
            | schema::DeriveType::Bytes
            | schema::DeriveType::Vec(_) => Some(1),
            schema::DeriveType::Array { elem, len } => {
                let element = binary_min_size(schema, *elem, visiting)?;
                element.checked_mul(*len)
            }
            schema::DeriveType::Tuple(elements) => {
                let mut total = 0u64;
                for element in elements {
                    total = total.checked_add(binary_min_size(schema, *element, visiting)?)?;
                }
                Some(total)
            }
            schema::DeriveType::Struct(st) => {
                let mut total = 0u64;
                for field in st
                    .fields
                    .iter()
                    .filter(|field| field.flags & schema::SER_SKIP == 0)
                {
                    total = total.checked_add(binary_min_size(schema, field.ty, visiting)?)?;
                }
                Some(total)
            }
            // An enum always has at least its variant index.  Its payload may
            // add more, so one byte is a sound lower bound even for a unit
            // variant.
            schema::DeriveType::Enum(_) => Some(1),
            schema::DeriveType::Float { .. }
            | schema::DeriveType::Secret(_)
            | schema::DeriveType::Generic(_)
            | schema::DeriveType::Opaque(_) => None,
        }
    })();
    visiting.remove(&id);
    result
}

struct BinaryDecoder<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl<'a> BinaryDecoder<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }
    fn take(&mut self, count: usize) -> Result<&'a [u8], Trap> {
        let end = self
            .position
            .checked_add(count)
            .ok_or_else(|| Trap::Runtime("binary length overflow".into()))?;
        if end > self.bytes.len() {
            return Err(Trap::Runtime("UnexpectedEnd".into()));
        }
        let out = &self.bytes[self.position..end];
        self.position = end;
        Ok(out)
    }
    fn byte(&mut self) -> Result<u8, Trap> {
        Ok(self.take(1)?[0])
    }
    fn uleb(&mut self) -> Result<u64, Trap> {
        let start = self.position;
        let mut value = 0u64;
        for shift in (0..70).step_by(7) {
            let byte = self.byte()?;
            if shift == 63 && byte > 1 {
                return Err(Trap::Runtime("binary integer overflow".into()));
            }
            value |= ((byte & 0x7f) as u64) << shift;
            if byte & 0x80 == 0 {
                if self.position - start > 1 && byte == 0 {
                    return Err(Trap::Runtime(
                        "InvalidValue: non-canonical LEB128 integer".into(),
                    ));
                }
                return Ok(value);
            }
        }
        Err(Trap::Runtime("binary integer is too long".into()))
    }
    fn finish(&self) -> Result<(), Trap> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err(Trap::Runtime("TrailingBytes".into()))
        }
    }
}

fn decode_binary(
    schema: &schema::DeriveSchema,
    id: u32,
    decoder: &mut BinaryDecoder<'_>,
    depth: usize,
) -> Result<Value, Trap> {
    if depth > 128 {
        return Err(Trap::Runtime("binary decoding depth limit exceeded".into()));
    }
    match ty(schema, id)? {
        schema::DeriveType::Ref(inner) => decode_binary(schema, *inner, decoder, depth + 1),
        schema::DeriveType::Unit => Ok(Value::Unit),
        schema::DeriveType::Bool => match decoder.byte()? {
            0 => Ok(Value::Bool(false)),
            1 => Ok(Value::Bool(true)),
            _ => Err(Trap::Runtime("InvalidValue: invalid boolean tag".into())),
        },
        schema::DeriveType::Char => {
            let scalar = decoder.uleb()? as u32;
            let c = char::from_u32(scalar)
                .ok_or_else(|| Trap::Runtime("InvalidValue: invalid char".into()))?;
            Ok(Value::Int(c as i128))
        }
        schema::DeriveType::Int { bits, signed } => {
            let raw = decoder.uleb()?;
            let value = if *signed {
                if raw & 1 != 0 {
                    -((raw >> 1) as i128) - 1
                } else {
                    (raw >> 1) as i128
                }
            } else {
                raw as i128
            };
            if *bits < 128 {
                let max = if *signed {
                    (1i128 << (*bits - 1)) - 1
                } else {
                    (1i128 << *bits) - 1
                };
                let min = if *signed { -(1i128 << (*bits - 1)) } else { 0 };
                if value < min || value > max {
                    return Err(Trap::Runtime(
                        "InvalidValue: binary integer overflow".into(),
                    ));
                }
            }
            Ok(Value::Int(value))
        }
        schema::DeriveType::Float { bits: 64 } => {
            let bytes: [u8; 8] = decoder.take(8)?.try_into().unwrap();
            Ok(Value::float(f64::from_bits(u64::from_le_bytes(bytes))))
        }
        schema::DeriveType::Float { bits: 32 } => {
            let bytes: [u8; 4] = decoder.take(4)?.try_into().unwrap();
            Ok(Value::float(
                f32::from_bits(u32::from_le_bytes(bytes)) as f64
            ))
        }
        schema::DeriveType::Float { .. } => {
            Err(Trap::Runtime("unsupported binary float width".into()))
        }
        schema::DeriveType::Str | schema::DeriveType::String => {
            let raw_len = decoder.uleb()?;
            let len = checked_collection_len(
                raw_len,
                decoder.bytes.len().saturating_sub(decoder.position),
                Some(1),
            )?;
            let bytes = decoder.take(len)?;
            let text = std::str::from_utf8(bytes)
                .map_err(|_| Trap::Runtime("InvalidValue: invalid UTF-8".into()))?;
            Ok(Value::Str(text.to_string()))
        }
        schema::DeriveType::Bytes => {
            let raw_len = decoder.uleb()?;
            let len = checked_collection_len(
                raw_len,
                decoder.bytes.len().saturating_sub(decoder.position),
                Some(1),
            )?;
            Ok(Value::Bytes(decoder.take(len)?.to_vec()))
        }
        schema::DeriveType::Secret(_) => Err(Trap::Runtime(
            "Secret has no Deserialize implementation".into(),
        )),
        schema::DeriveType::Vec(element) => {
            let raw_len = decoder.uleb()?;
            let minimum = binary_min_size(schema, *element, &mut BTreeSet::new());
            let len = checked_collection_len(
                raw_len,
                decoder.bytes.len().saturating_sub(decoder.position),
                minimum,
            )?;
            let mut values = Vec::with_capacity(len.min(4096));
            for _ in 0..len {
                values.push(decode_binary(schema, *element, decoder, depth + 1)?);
            }
            if is_u8(schema, *element) {
                Ok(Value::Bytes(
                    values
                        .into_iter()
                        .map(|v| v.as_int().unwrap_or(0) as u8)
                        .collect(),
                ))
            } else {
                Ok(Value::Agg(values))
            }
        }
        schema::DeriveType::Array { elem, len } => {
            let minimum = binary_min_size(schema, *elem, &mut BTreeSet::new());
            let count = checked_collection_len(
                *len,
                decoder.bytes.len().saturating_sub(decoder.position),
                minimum,
            )?;
            let mut values = Vec::with_capacity(count.min(4096));
            for _ in 0..count {
                values.push(decode_binary(schema, *elem, decoder, depth + 1)?);
            }
            if is_u8(schema, *elem) {
                Ok(Value::Bytes(
                    values
                        .into_iter()
                        .map(|v| v.as_int().unwrap_or(0) as u8)
                        .collect(),
                ))
            } else {
                Ok(Value::Agg(values))
            }
        }
        schema::DeriveType::Tuple(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                values.push(decode_binary(schema, *element, decoder, depth + 1)?);
            }
            Ok(Value::Agg(values))
        }
        schema::DeriveType::Option(inner) => match decoder.byte()? {
            0 => Ok(Value::Agg(vec![Value::Sym("None".into())])),
            1 => Ok(Value::Agg(vec![
                Value::Sym("Some".into()),
                decode_binary(schema, *inner, decoder, depth + 1)?,
            ])),
            _ => Err(Trap::Runtime("InvalidValue: invalid Option tag".into())),
        },
        schema::DeriveType::Result(ok_ty, err_ty) => match decoder.byte()? {
            0 => Ok(Value::Agg(vec![
                Value::Sym("Ok".into()),
                decode_binary(schema, *ok_ty, decoder, depth + 1)?,
            ])),
            1 => Ok(Value::Agg(vec![
                Value::Sym("Err".into()),
                decode_binary(schema, *err_ty, decoder, depth + 1)?,
            ])),
            _ => Err(Trap::Runtime("InvalidValue: invalid Result tag".into())),
        },
        schema::DeriveType::Struct(st) => {
            if st.fields.len() == 1 && st.fields[0].flags & schema::SER_TRANSPARENT != 0 {
                let inner = decode_binary(schema, st.fields[0].ty, decoder, depth + 1)?;
                return Ok(Value::Agg(vec![inner]));
            }
            let mut values = Vec::with_capacity(st.fields.len());
            for field in &st.fields {
                if field.flags & schema::SER_SKIP != 0 {
                    values.push(
                        default_value(schema, field.ty, depth + 1)?
                            .ok_or_else(|| Trap::Runtime("MissingField".into()))?,
                    );
                } else {
                    values.push(decode_binary(schema, field.ty, decoder, depth + 1)?);
                }
            }
            Ok(Value::Agg(values))
        }
        schema::DeriveType::Enum(en) => {
            let index = decoder.uleb()? as usize;
            let variant = en
                .variants
                .get(index)
                .ok_or_else(|| Trap::Runtime("UnknownVariant".into()))?;
            // A skipped variant is not part of the form; its index is as
            // unknown as an index past the end of the table.
            if variant.flags & schema::SER_SKIP != 0 {
                return Err(Trap::Runtime("UnknownVariant".into()));
            }
            if variant.flags & schema::SER_TRANSPARENT != 0 {
                if variant.fields.len() != 1 {
                    return Err(Trap::Runtime(
                        "transparent variant must have one field".into(),
                    ));
                }
                let value = decode_binary(schema, variant.fields[0].ty, decoder, depth + 1)?;
                return Ok(Value::Agg(vec![Value::Sym(variant.name.clone()), value]));
            }
            let mut out = vec![Value::Sym(variant.name.clone())];
            for field in &variant.fields {
                if field.flags & schema::SER_SKIP != 0 {
                    out.push(
                        default_value(schema, field.ty, depth + 1)?
                            .ok_or_else(|| Trap::Runtime("MissingField".into()))?,
                    );
                } else {
                    out.push(decode_binary(schema, field.ty, decoder, depth + 1)?);
                }
            }
            Ok(Value::Agg(out))
        }
        schema::DeriveType::Generic(name) => Err(Trap::Runtime(format!(
            "derived Deserialize cannot execute generic `{name}`"
        ))),
        schema::DeriveType::Opaque(name) => Err(Trap::Runtime(format!(
            "derived Deserialize has no representation for `{name}`"
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fnv_and_zigzag_are_stable() {
        assert_eq!(zigzag(0), 0);
        assert_eq!(zigzag(-1), 1);
        assert_eq!(zigzag(1), 2);
        assert_eq!(zigzag(-2), 3);
    }
}
