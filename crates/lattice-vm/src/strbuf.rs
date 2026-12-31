//! The owned-string runtime (§12.2 `String`).
//!
//! A `String` is a heap *object* at a stable address:
//!
//! ```text
//! offset 0  : u64 len      current byte length
//! offset 8  : u64 cap      capacity of the byte block
//! offset 16 : u64 data     payload pointer of a normal allocation
//! ```
//!
//! Growth reallocates the bytes, never the object, so `push_str(&mut self, …)`
//! needs no rebinding of the owner and a `&mut String` parameterized function
//! mutates the caller's string. The byte block is an ordinary allocation, so
//! its header length is kept equal to `len` and `as_str` yields a `&str` that
//! `lat_alloc_len` reads exactly like a literal.
//!
//! This module executes the same layout the hosted C runtime (`lat_str_*`)
//! implements, so a program that appends in a loop produces the same bytes in
//! both executors. Values that came from a compiler-generated traversal are
//! still copy-valued `Value::Str`s (the VM's reflective walker carries bytes in
//! the value), so every operation accepts both shapes and reports the same
//! result for each.

use crate::derive::{DerivedHost, DerivedResult};
use crate::machine::Trap;
use crate::value::Value;

/// Bytes of the `String` object itself.
pub const STRING_OBJECT_BYTES: usize = 64;
const LEN_OFFSET: usize = 0;
const CAP_OFFSET: usize = 8;
const DATA_OFFSET: usize = 16;
/// Smallest byte block a growing string allocates.
const MIN_CAPACITY: usize = 8;

/// Whether `target` is one of the string runtime's builtins.
pub fn is_builtin(target: &str) -> bool {
    target.starts_with("__lat_str_")
}

fn require(args: &[Value], count: usize, operation: &str) -> Result<(), Trap> {
    if args.len() != count {
        return Err(Trap::Runtime(format!(
            "`{operation}` expects {count} argument(s), got {}",
            args.len()
        )));
    }
    Ok(())
}

fn read_u64(host: &dyn DerivedHost, ptr: u32, offset: usize) -> Result<u64, Trap> {
    let bytes = host.arena().read(ptr, offset, 8)?;
    let mut word = [0u8; 8];
    word.copy_from_slice(bytes);
    Ok(u64::from_le_bytes(word))
}

fn write_u64(host: &mut dyn DerivedHost, ptr: u32, offset: usize, value: u64) -> Result<(), Trap> {
    host.arena_mut().write(ptr, offset, &value.to_le_bytes())
}

fn write_bytes(
    host: &mut dyn DerivedHost,
    ptr: u32,
    offset: usize,
    bytes: &[u8],
) -> Result<(), Trap> {
    host.arena_mut().write(ptr, offset, bytes)
}

/// The bytes of a string value, in either representation.
fn bytes_of(host: &dyn DerivedHost, value: &Value) -> Result<Vec<u8>, Trap> {
    match value {
        Value::Str(text) => Ok(text.as_bytes().to_vec()),
        Value::Bytes(bytes) => Ok(bytes.clone()),
        Value::Ptr(ptr) => {
            let len = read_u64(host, *ptr, LEN_OFFSET)? as usize;
            let data = read_u64(host, *ptr, DATA_OFFSET)? as u32;
            if len == 0 {
                return Ok(Vec::new());
            }
            Ok(host.arena().read(data, 0, len)?.to_vec())
        }
        // A `&str`/`&[u8]` view: its own bytes and count, so a view of a buffer's
        // inline bytes reads exactly those (D-01.4/D-01.5).
        Value::Slice { ptr, len, .. } => {
            if *len == 0 {
                return Ok(Vec::new());
            }
            Ok(host.arena().read(*ptr, 0, *len as usize)?.to_vec())
        }
        other => Err(Trap::Unsupported(format!(
            "`{other:?}` is not a string value"
        ))),
    }
}

/// A fresh object with an empty byte block.
fn new_object(host: &mut dyn DerivedHost) -> Result<u32, Trap> {
    let object = host.arena_mut().alloc(STRING_OBJECT_BYTES)?;
    let data = host.arena_mut().alloc(MIN_CAPACITY)?;
    write_u64(host, object, LEN_OFFSET, 0)?;
    write_u64(host, object, CAP_OFFSET, MIN_CAPACITY as u64)?;
    write_u64(host, object, DATA_OFFSET, u64::from(data))?;
    Ok(object)
}

/// An object holding a copy of `bytes`.
fn object_from_bytes(host: &mut dyn DerivedHost, bytes: &[u8]) -> Result<u32, Trap> {
    let object = host.arena_mut().alloc(STRING_OBJECT_BYTES)?;
    let capacity = bytes.len().max(MIN_CAPACITY);
    let data = host.arena_mut().alloc(capacity)?;
    write_bytes(host, data, 0, bytes)?;
    write_u64(host, object, LEN_OFFSET, bytes.len() as u64)?;
    write_u64(host, object, CAP_OFFSET, capacity as u64)?;
    write_u64(host, object, DATA_OFFSET, u64::from(data))?;
    Ok(object)
}

/// The escaping rule of `{:?}` for `char` and `&str` (§12.2).
///
/// It is fixed here and implemented identically by the hosted runtime
/// (`lat_str_append_escaped_byte`), because the two executors have to produce
/// the same bytes: `\t`, `\r`, `\n`, `\\` and the surrounding quote are
/// escaped, every other byte below `0x20` and `0x7f` becomes `\u{..}` with
/// lowercase hex, and everything else — including the bytes of a non-ASCII code
/// point — is copied through. That last clause is where this differs from
/// Rust's `{:?}`, which also escapes non-ASCII control characters: escaping
/// those would need Unicode tables in the C runtime, and a disagreement between
/// the executors is worse than a narrower escape set that both implement.
fn escape_debug(bytes: &[u8], quote: u8) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::with_capacity(bytes.len());
    for &byte in bytes {
        match byte {
            b'\t' => out.extend_from_slice(b"\\t"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\\' => out.extend_from_slice(b"\\\\"),
            byte if byte == quote => {
                out.push(b'\\');
                out.push(quote);
            }
            byte if byte < 0x20 || byte == 0x7f => {
                out.extend_from_slice(format!("\\u{{{byte:x}}}").as_bytes());
            }
            // A byte, not a `char`: the bytes of a non-ASCII code point pass
            // through unchanged, because the escape set above is byte-shaped.
            byte => out.push(byte),
        }
    }
    out
}

/// The shortest decimal digits that parse back to `value` (§12.2).
///
/// The loop is the C runtime's (`lat_str_push_float`): widen the precision until
/// the correctly-rounded decimal parses back to the identical value, which is
/// the shortest such decimal by construction — a shorter one would have matched
/// earlier. Both executors therefore agree about a digit, which is what makes a
/// formatting divergence a backend bug rather than a rounding style.
fn shortest_digits(value: f64, single: bool) -> (Vec<u8>, i32) {
    let max = if single { 9 } else { 17 };
    for precision in 1..=max {
        let text = format!("{:.*e}", precision - 1, value);
        let round_trips = if single {
            text.parse::<f32>()
                .map(|back| back == value as f32)
                .unwrap_or(false)
        } else {
            text.parse::<f64>()
                .map(|back| back == value)
                .unwrap_or(false)
        };
        if !round_trips {
            continue;
        }
        let (mantissa, exponent) = text.split_once('e').unwrap_or((text.as_str(), "0"));
        let mut digits: Vec<u8> = mantissa
            .bytes()
            .filter(|byte| byte.is_ascii_digit())
            .collect();
        // A trailing zero would mean a shorter precision already matched.
        while digits.len() > 1 && digits.last() == Some(&b'0') {
            digits.pop();
        }
        return (digits, exponent.parse::<i32>().unwrap_or(0));
    }
    // 17 digits (`9` for `f32`) always round-trip; this is unreachable for a
    // finite value, and the caller has already excluded the non-finite ones.
    (b"NaN".to_vec(), 0)
}

/// Render `{}`/`{:?}` of a float (§12.2).
///
/// §12.2 fixes the shape of the text, not only its digits: exponent form iff
/// `|x| >= 1e16` or `0 < |x| < 1e-4`, no trailing `.0` for an integral value in
/// `Display`, and in `Debug` a `.` or an exponent always present.
pub fn render_float(value: f64, single: bool, debug: bool) -> Vec<u8> {
    if value.is_nan() {
        return b"NaN".to_vec();
    }
    // The sign of a zero is not `value < 0`, so read it from the sign bit.
    let negative = value.is_sign_negative();
    let magnitude = if negative { -value } else { value };
    if magnitude.is_infinite() {
        return if negative {
            b"-inf".to_vec()
        } else {
            b"inf".to_vec()
        };
    }
    let (digits, exponent) = shortest_digits(magnitude, single);
    let mut out = Vec::with_capacity(32);
    if negative {
        out.push(b'-');
    }
    let exponent_form = exponent >= 16 || exponent <= -5;
    if exponent_form {
        out.push(digits[0]);
        if digits.len() > 1 {
            out.push(b'.');
            out.extend_from_slice(&digits[1..]);
        }
        out.push(b'e');
        out.extend_from_slice(exponent.to_string().as_bytes());
    } else if exponent >= 0 {
        let whole = exponent as usize + 1;
        if digits.len() > whole {
            out.extend_from_slice(&digits[..whole]);
            out.push(b'.');
            out.extend_from_slice(&digits[whole..]);
        } else {
            out.extend_from_slice(&digits);
            out.resize(out.len() + (whole - digits.len()), b'0');
        }
    } else {
        out.push(b'0');
        out.push(b'.');
        out.resize(out.len() + (-exponent as usize - 1), b'0');
        out.extend_from_slice(&digits);
    }
    // `Debug` keeps a `.` or an exponent: `1.0` and `1e16`, but never `1e16.0`.
    if debug && !exponent_form && !out.contains(&b'.') {
        out.extend_from_slice(b".0");
    }
    out
}

/// Append bytes to a string value, growing the object's byte block in place.
///
/// A `String` is a heap object at a stable address, so the caller's operand
/// keeps pointing at the same string; a copy-valued `Value::Str` is rebuilt as
/// a new value and reported back through `updates`.
fn append_bytes(
    host: &mut dyn DerivedHost,
    target: &Value,
    extra: &[u8],
) -> Result<DerivedResult, Trap> {
    match target {
        Value::Ptr(ptr) => {
            let object = *ptr;
            let len = read_u64(host, object, LEN_OFFSET)? as usize;
            let capacity = read_u64(host, object, CAP_OFFSET)? as usize;
            let data = read_u64(host, object, DATA_OFFSET)? as u32;
            let needed = len + extra.len();
            let data = if needed > capacity {
                let grown = needed.max(capacity.saturating_mul(2)).max(MIN_CAPACITY);
                let next = host.arena_mut().alloc(grown)?;
                if len != 0 {
                    let old = host.arena().read(data, 0, len)?.to_vec();
                    write_bytes(host, next, 0, &old)?;
                }
                host.arena_mut().free(data)?;
                write_u64(host, object, CAP_OFFSET, grown as u64)?;
                write_u64(host, object, DATA_OFFSET, u64::from(next))?;
                next
            } else {
                data
            };
            write_bytes(host, data, len, extra)?;
            write_u64(host, object, LEN_OFFSET, needed as u64)?;
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        value => {
            let mut bytes = bytes_of(host, value)?;
            bytes.extend_from_slice(extra);
            let text = String::from_utf8(bytes)
                .map_err(|_| Trap::Runtime("string bytes are not valid UTF-8".to_string()))?;
            Ok(DerivedResult::updated(0, Value::Str(text), Value::Unit))
        }
    }
}

/// Execute one `__lat_str_*` builtin.
/// The code point at byte `off`, packed with its UTF-8 width as
/// `(cp << 3) | width` — the lowering of a text iterate form (§3.3) reads the
/// char as `packed >> 3` and advances its byte cursor by `packed & 7`. The
/// decode masks continuation bytes without validating them: a text value is
/// valid UTF-8 by construction (`String`/`&str` are built from checked
/// sources), so validation could only turn a lowering bug into a trap; past
/// the end the replacement char with width 1 keeps the cursor moving instead
/// of trapping. The C runtime's `lat_str_decode_at` is the same algorithm.
fn decode_at(bytes: &[u8], off: usize) -> u64 {
    const REPLACEMENT: u64 = 0xFFFD;
    if off >= bytes.len() {
        return (REPLACEMENT << 3) | 1;
    }
    let b0 = bytes[off];
    let (mut cp, width) = if b0 < 0x80 {
        (u64::from(b0), 1usize)
    } else if b0 < 0xE0 {
        (u64::from(b0 & 0x1F), 2)
    } else if b0 < 0xF0 {
        (u64::from(b0 & 0x0F), 3)
    } else {
        (u64::from(b0 & 0x07), 4)
    };
    for k in 1..width {
        let b = bytes.get(off + k).copied().unwrap_or(0);
        cp = (cp << 6) | u64::from(b & 0x3F);
    }
    (cp << 3) | width as u64
}

pub fn execute(
    target: &str,
    args: &[Value],
    host: &mut dyn DerivedHost,
) -> Result<DerivedResult, Trap> {
    let operation = target
        .strip_prefix("__lat_str_")
        .ok_or_else(|| Trap::Runtime(format!("malformed string call `{target}`")))?;
    match operation {
        "new" => {
            require(args, 0, operation)?;
            Ok(DerivedResult::plain(Value::Ptr(new_object(host)?)))
        }
        "from_str" => {
            require(args, 1, operation)?;
            let bytes = bytes_of(host, &args[0])?;
            Ok(DerivedResult::plain(Value::Ptr(object_from_bytes(
                host, &bytes,
            )?)))
        }
        // `StringBuf[cap]::from_str(&str) -> Result[own Self, cap]`: copy the
        // source bytes into the buffer's data area (`shift` bytes past its own
        // length header) and answer the copied length, or the refusal sentinel
        // when the source does not fit. The sentinel is `u64::MAX` — the value
        // lowering compares against in the `u64` result type (the native
        // runtime answers the same bits as `-1i64`). The buffer layout is
        // lowering's, not the owned string's.
        "buf_from_str" => {
            require(args, 4, operation)?;
            let Value::Ptr(base) = args[0] else {
                return Err(Trap::Runtime(
                    "`from_str` destination is not a buffer".into(),
                ));
            };
            let shift = args[1].as_int().unwrap_or(0).max(0) as usize;
            let capacity = args[2].as_int().unwrap_or(0).max(0) as usize;
            let bytes = bytes_of(host, &args[3])?;
            if bytes.len() > capacity {
                return Ok(DerivedResult::plain(Value::Int(u64::MAX as i128)));
            }
            host.arena_mut().write(base, shift, &bytes)?;
            Ok(DerivedResult::plain(Value::Int(bytes.len() as i128)))
        }
        // `Display` for `StringBuf`/`ByteBuf` is their contents (§12.2): the
        // bytes are read from the block at `shift` with the stored length and
        // appended like any other string.
        "push_buf" => {
            require(args, 4, operation)?;
            let Value::Ptr(base) = args[1] else {
                return Err(Trap::Runtime("`Display` source is not a buffer".into()));
            };
            let shift = args[2].as_int().unwrap_or(0).max(0) as usize;
            let len = args[3].as_int().unwrap_or(0).max(0) as usize;
            let bytes = if len == 0 {
                Vec::new()
            } else {
                host.arena().read(base, shift, len)?.to_vec()
            };
            execute(
                "__lat_str_push",
                &[args[0].clone(), Value::Bytes(bytes)],
                host,
            )
        }
        "len" => {
            require(args, 1, operation)?;
            let len = match &args[0] {
                Value::Ptr(ptr) => read_u64(host, *ptr, LEN_OFFSET)?,
                value => bytes_of(host, value)?.len() as u64,
            };
            Ok(DerivedResult::plain(Value::Int(i128::from(len))))
        }
        // Codepoint count of a text view (§3.3 iterate form): the bound a text
        // loop counts characters against. Lead bytes are exactly the bytes
        // that are not continuations (`10xxxxxx`).
        "char_count" => {
            require(args, 1, operation)?;
            let bytes = bytes_of(host, &args[0])?;
            let n = bytes.iter().filter(|&&b| b & 0xC0 != 0x80).count();
            Ok(DerivedResult::plain(Value::Int(n as i128)))
        }
        "decode_at" => {
            require(args, 2, operation)?;
            let bytes = bytes_of(host, &args[0])?;
            let off = args[1].as_int().unwrap_or(0).max(0) as usize;
            Ok(DerivedResult::plain(Value::Int(i128::from(decode_at(
                &bytes, off,
            )))))
        }
        // `String::as_str()` (§12.2) is a view on the object's bytes: the address
        // of the payload and its count, with no copy (D-01.5).
        "as_str" | "as_bytes" => {
            require(args, 1, operation)?;
            // §12.2: `as_str` and `as_bytes` are the same view with opposite
            // kinds; the kind rides in the value because the reflect layer
            // materialises by it (D-01.4).
            let text = operation == "as_str";
            match &args[0] {
                Value::Ptr(ptr) => {
                    let len = read_u64(host, *ptr, LEN_OFFSET)?;
                    let data = read_u64(host, *ptr, DATA_OFFSET)? as u32;
                    Ok(DerivedResult::plain(Value::Slice {
                        ptr: data,
                        len,
                        text,
                    }))
                }
                // A copy-valued string has no address of its own, so the view
                // materialises its bytes once.
                value => {
                    let bytes = bytes_of(host, value)?;
                    let len = bytes.len() as u64;
                    let ptr = host.arena_mut().alloc(bytes.len().max(1))?;
                    host.arena_mut().write(ptr, 0, &bytes)?;
                    Ok(DerivedResult::plain(Value::Slice { ptr, len, text }))
                }
            }
        }
        "push" => {
            require(args, 2, operation)?;
            let extra = bytes_of(host, &args[1])?;
            append_bytes(host, &args[0], &extra)
        }
        // §12.2 formatting: a scalar is rendered by the runtime and appended,
        // so `format!`'s typed holes need no `Formatter` object to thread. The
        // third operand is the debug flag: `{}` and `{:?}` of an integer agree,
        // of a `bool`/`char` they do not (`true` vs `'c'`).
        "push_u64" => {
            require(args, 3, operation)?;
            let value = args[1].as_int().unwrap_or(0) as u64;
            append_bytes(host, &args[0], value.to_string().as_bytes())
        }
        "push_i64" => {
            require(args, 3, operation)?;
            let value = args[1].as_int().unwrap_or(0) as i64;
            append_bytes(host, &args[0], value.to_string().as_bytes())
        }
        "push_bool" => {
            require(args, 3, operation)?;
            let value = args[1].as_int().unwrap_or(0) != 0;
            append_bytes(host, &args[0], if value { b"true" } else { b"false" })
        }
        "push_char" => {
            require(args, 3, operation)?;
            let code = args[1].as_int().unwrap_or(0);
            let ch = u32::try_from(code)
                .ok()
                .and_then(char::from_u32)
                .ok_or_else(|| {
                    Trap::Runtime(format!(
                        "`{{}}` on a `char` that is not a scalar value: {code}"
                    ))
                })?;
            let debug = args[2].as_int().unwrap_or(0) != 0;
            let text = if debug {
                let mut quoted = vec![b'\''];
                quoted.extend_from_slice(&escape_debug(
                    ch.encode_utf8(&mut [0u8; 4]).as_bytes(),
                    b'\'',
                ));
                quoted.push(b'\'');
                quoted
            } else {
                ch.to_string().into_bytes()
            };
            append_bytes(host, &args[0], &text)
        }
        "push_debug" => {
            require(args, 2, operation)?;
            let bytes = bytes_of(host, &args[1])?;
            let mut quoted = vec![b'"'];
            quoted.extend_from_slice(&escape_debug(&bytes, b'"'));
            quoted.push(b'"');
            append_bytes(host, &args[0], &quoted)
        }
        // §12.2 float rendering: shortest round-trip digits, `Debug` keeping a
        // `.` or an exponent. `f32` and `f64` are the widths §12.2 names; the
        // narrower types are refused at lowering, not rendered here.
        "push_f64" | "push_f32" => {
            require(args, 3, operation)?;
            let value = args[1].as_float().unwrap_or(0.0);
            let debug = args[2].as_int().unwrap_or(0) != 0;
            let text = render_float(value, operation == "push_f32", debug);
            append_bytes(host, &args[0], &text)
        }
        "clear" => {
            require(args, 1, operation)?;
            match &args[0] {
                Value::Ptr(ptr) => {
                    write_u64(host, *ptr, LEN_OFFSET, 0)?;
                    Ok(DerivedResult::updated(0, Value::Ptr(*ptr), Value::Unit))
                }
                _ => Ok(DerivedResult::updated(
                    0,
                    Value::Str(String::new()),
                    Value::Unit,
                )),
            }
        }
        "free" => {
            require(args, 1, operation)?;
            if let Value::Ptr(ptr) = &args[0] {
                let data = read_u64(host, *ptr, DATA_OFFSET)? as u32;
                if data != 0 {
                    host.arena_mut().free(data)?;
                    write_u64(host, *ptr, DATA_OFFSET, 0)?;
                }
                host.arena_mut().free(*ptr)?;
            }
            Ok(DerivedResult::plain(Value::Unit))
        }
        other => Err(Trap::Runtime(format!(
            "unknown string runtime operation `{other}`"
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::DerivedHost;
    use crate::machine::Arena;

    struct Host {
        arena: Arena,
    }

    impl DerivedHost for Host {
        fn arena(&self) -> &Arena {
            &self.arena
        }
        fn arena_mut(&mut self) -> &mut Arena {
            &mut self.arena
        }
        fn call_default(&mut self, type_name: &str) -> Result<Value, Trap> {
            Err(Trap::NoSuchFunction(type_name.to_string()))
        }
        fn vector_elements(&mut self, _object: u32) -> &mut Vec<Value> {
            unreachable!("the string runtime never touches vector elements")
        }
        fn drop_vector(&mut self, _object: u32) {}
    }

    #[test]
    fn decode_at_packs_codepoint_and_width_and_clamps() {
        // "aé€" — 1, 2 and 3-byte chars (Block 9): the pack is
        // `(code << 3) | width`, the two halves the text iterate form reads.
        let bytes = "aé€".as_bytes();
        let at = |off: usize| decode_at(bytes, off);
        assert_eq!(at(0), (97 << 3) | 1);
        assert_eq!(at(1), (233 << 3) | 2);
        assert_eq!(at(3), (8364 << 3) | 3);
        // Past the end: replacement char, width 1 — defined, never a trap.
        assert_eq!(at(6), (0xFFFD << 3) | 1);
        assert_eq!(at(100), (0xFFFD << 3) | 1);
        // Truncated tail (unreachable for valid UTF-8): zero-padded decode —
        // the missing third byte still shifts the accumulator once.
        assert_eq!(decode_at(&[0xE2, 0x82], 0), 66563);
    }

    #[test]
    fn char_count_counts_lead_bytes() {
        let mut h = host();
        let mut run = |text: &str| {
            execute(
                "__lat_str_char_count",
                &[Value::Str(text.to_string())],
                &mut h,
            )
            .unwrap()
            .value
        };
        assert_eq!(run(""), Value::Int(0));
        assert_eq!(run("abc"), Value::Int(3));
        assert_eq!(run("aé€\u{1F600}"), Value::Int(4));
        // The decode builtin through the same entry the machine dispatches.
        let packed = execute(
            "__lat_str_decode_at",
            &[Value::Str("aé€".to_string()), Value::Int(3)],
            &mut h,
        )
        .unwrap()
        .value;
        assert_eq!(packed, Value::Int(((8364 << 3) | 3) as i128));
    }

    fn host() -> Host {
        Host {
            arena: Arena::new(1 << 16),
        }
    }

    /// Build `own String` and read it back: the object is the same address
    /// after growth, and the bytes are the concatenation in order.
    #[test]
    fn push_grows_in_place_and_keeps_order() {
        let mut h = host();
        let DerivedResult { value, .. } = execute("__lat_str_new", &[], &mut h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("`String::new` is an object");
        };
        for part in ["ab", "cd", "ef"] {
            execute(
                "__lat_str_push",
                &[Value::Ptr(object), Value::Str(part.to_string())],
                &mut h,
            )
            .unwrap();
        }
        let len = execute("__lat_str_len", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len.value, Value::Int(6));
        let text = execute("__lat_str_as_str", &[Value::Ptr(object)], &mut h).unwrap();
        // `as_str` is a view on the object's bytes, not a copy of them.
        let data = read_u64(&h, object, DATA_OFFSET).unwrap() as u32;
        assert_eq!(
            text.value,
            Value::Slice {
                ptr: data,
                len: 6,
                text: true
            }
        );
        assert_eq!(h.arena.read(data, 0, 6).unwrap(), b"abcdef");
    }

    /// Crossing the capacity boundary reallocates the bytes, not the object.
    #[test]
    fn growth_reallocates_bytes_only() {
        let mut h = host();
        let DerivedResult { value, .. } =
            execute("__lat_str_from_str", &[Value::Str("x".repeat(64))], &mut h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("`String::from_str` is an object");
        };
        let before = read_u64(&h, object, DATA_OFFSET).unwrap();
        execute(
            "__lat_str_push",
            &[Value::Ptr(object), Value::Str("y".repeat(64))],
            &mut h,
        )
        .unwrap();
        let after = read_u64(&h, object, DATA_OFFSET).unwrap();
        assert_ne!(before, after, "the byte block moved");
        let text = execute("__lat_str_as_str", &[Value::Ptr(object)], &mut h).unwrap();
        let Value::Slice { ptr, len, text } = text.value else {
            panic!("a string view");
        };
        assert!(text, "`as_str` yields text, not bytes");
        // The view follows the bytes, not the object: growth moved them.
        assert_eq!(ptr, after as u32);
        assert_eq!(len, 128);
        let bytes = h.arena.read(ptr, 0, len as usize).unwrap();
        assert!(bytes.starts_with("x".repeat(64).as_bytes()));
        assert!(bytes.ends_with("y".repeat(64).as_bytes()));
    }

    /// `clear` keeps the allocation and reports an empty string.
    #[test]
    fn clear_empties_without_growing() {
        let mut h = host();
        let DerivedResult { value, .. } =
            execute("__lat_str_from_str", &[Value::Str("abc".into())], &mut h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("an object");
        };
        execute("__lat_str_clear", &[Value::Ptr(object)], &mut h).unwrap();
        let len = execute("__lat_str_len", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len.value, Value::Int(0));
        let cap = read_u64(&h, object, CAP_OFFSET).unwrap();
        assert!(cap >= 3, "the allocation survives `clear`");
    }

    /// `free` releases both blocks: a second free traps instead of silently
    /// succeeding on a stale pointer.
    #[test]
    fn free_releases_both_blocks() {
        let mut h = host();
        let DerivedResult { value, .. } =
            execute("__lat_str_from_str", &[Value::Str("abc".into())], &mut h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("an object");
        };
        execute("__lat_str_free", &[Value::Ptr(object)], &mut h).unwrap();
        assert!(execute("__lat_str_free", &[Value::Ptr(object)], &mut h).is_err());
    }

    /// A copy-valued string (the shape a compiler-generated traversal returns)
    /// is accepted by every operation and gives the same answers.
    #[test]
    fn copy_valued_strings_agree() {
        let mut h = host();
        let len = execute("__lat_str_len", &[Value::Str("héllo".into())], &mut h).unwrap();
        assert_eq!(len.value, Value::Int(6), "byte length, not characters");
        let pushed = execute(
            "__lat_str_push",
            &[Value::Str("ab".into()), Value::Str("cd".into())],
            &mut h,
        )
        .unwrap();
        assert_eq!(pushed.update, Some((0, Value::Str("abcd".into()))));
    }
}
