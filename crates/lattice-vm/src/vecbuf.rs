//! The owned-vector runtime (§12.2 `Vec[T]`).
//!
//! A `Vec` is a heap object at a stable address, the same shape as a `String`
//! plus the element size:
//!
//! ```text
//! offset 0  : u64 len        number of live elements
//! offset 8  : u64 cap        element capacity
//! offset 16 : u64 data       an ordinary allocation of `cap * elem_size` bytes
//! offset 24 : u64 elem_size  bytes per element, fixed by the first push
//! ```
//!
//! The object never moves, so `push(&mut self, v: own T)` grows the element
//! block without rebinding the owner — a vector passed as `&mut Vec[T]` is
//! appended to in place.
//!
//! Elements are kept as values here, not as bytes — with one exception. An
//! aggregate element is a `Value::Agg`, and a byte buffer would have to invent an
//! encoding per element type. But a `u64` element has no encoding problem: it is
//! one eight-byte lane, and the front end says so once, at `Vec::new`
//! (`__lat_vec_lane`). From then on the element lives **in the block**, packed,
//! and the side table is not touched: a read is one `load` at `data + i * 8` and a
//! push is one store. That is DEVIATIONS D-98 step 3 — while an element is a
//! `Value` in a table kept by the runtime, no machine code can load it at all.
//!
//! The native runtime stores every element as `elem_size` bytes, so for a `u64`
//! vector the two executors now agree on the *storage* and not only on the
//! answers; for the other element types the VM keeps the value and native keeps
//! the bytes, and the answers are what is shared.
//!
//! Offset 32 records what the elements own (DEVIATIONS D-01.2):
//!
//! ```text
//! 0 : the elements own nothing — a `Copy` element, so `clear`/`free` release the
//!     block and never an element
//! 1 : every element is an owned `String` — an object `{len, cap, data}`
//! 2 : every element is an owned `Vec` — so releasing it recurses
//! ```
//!
//! The kind is a property of the static element type, so the front end writes it
//! once at `Vec::new`; the runtime never guesses it from the bytes.

use crate::derive::{DerivedHost, DerivedResult};
use crate::machine::{write_scalar, Trap};
use crate::value::Value;
use lattice_lir::lir::LirTy;

/// Bytes of the `Vec` object itself.
pub const VECTOR_OBJECT_BYTES: usize = 64;
pub(crate) const LEN_OFFSET: usize = 0;
const CAP_OFFSET: usize = 8;
pub(crate) const DATA_OFFSET: usize = 16;
pub(crate) const ELEM_SIZE_OFFSET: usize = 24;
const KIND_OFFSET: usize = 32;
/// Elements the first push reserves.
const MIN_CAPACITY: u64 = 8;
/// Bytes of a packed lane: the element width the runtime knows today, written by
/// the front end at `Vec::new` (`__lat_vec_lane`). `elem_size == 0` means the
/// elements are values in the runtime's table, not lanes in the block.
pub const LANE_BYTES: u64 = 8;
/// The element owns nothing: a `Copy` element.
pub const KIND_COPY: u64 = 0;
/// Every element is an owned `String`.
pub const KIND_STRING: u64 = 1;
/// Every element is an owned `Vec`, whose own kind decides what it owns.
pub const KIND_VEC: u64 = 2;

/// Whether `target` is one of the vector runtime's builtins.
pub fn is_builtin(target: &str) -> bool {
    target.starts_with("__lat_vec_")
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

/// The four words of the object every element operation needs, read in one go.
///
/// Every element operation needs several of them, and each `Arena::read` is a
/// lookup of the block that contains the pointer — so reading the header once and
/// passing it down is what keeps a `push` (the shape a renderer spends its time in,
/// `docs/BENCH.md` §2.23) from paying for the same lookup four times. Measured:
/// asking the object separately for `len`, `elem_size` and `data` cost `vec`
/// 3 %/9 % in the interpreter and the JIT before this snapshot existed.
#[derive(Clone, Copy, Debug)]
struct Header {
    len: u64,
    cap: u64,
    data: u32,
    elem_size: u64,
}

impl Header {
    /// Whether the elements are packed `u64` lanes in the block rather than values
    /// in the runtime's table. The width is written once, from the static element
    /// type; the runtime never guesses it from the bytes.
    fn packed(&self) -> bool {
        self.elem_size == LANE_BYTES
    }

    /// Bytes per element in the block. A packed vector counts eight per element;
    /// the table path keeps one, so `cap * size` still sizes the block the native
    /// runtime would have allocated.
    fn stride(&self) -> u64 {
        if self.packed() {
            LANE_BYTES
        } else {
            1
        }
    }
}

fn header(host: &dyn DerivedHost, object: u32) -> Result<Header, Trap> {
    let bytes = host.arena().read(object, 0, ELEM_SIZE_OFFSET + 8)?;
    let word = |at: usize| {
        let mut w = [0u8; 8];
        w.copy_from_slice(&bytes[at..at + 8]);
        u64::from_le_bytes(w)
    };
    Ok(Header {
        len: word(LEN_OFFSET),
        cap: word(CAP_OFFSET),
        data: word(DATA_OFFSET) as u32,
        elem_size: word(ELEM_SIZE_OFFSET),
    })
}

/// The lane a value occupies in a packed vector.
///
/// The static element type is `u64`, so this is the write the native runtime does
/// with an eight-byte `memcpy`: a value that is not an integer cannot be stored in
/// a lane, and a hand-written LIR that tries is refused rather than narrowed.
fn lane_of(value: &Value) -> Result<u64, Trap> {
    match value {
        Value::Int(i) => Ok(*i as u64),
        other => Err(Trap::Unsupported(format!(
            "`{other:?}` is not a `u64` element of a packed vector"
        ))),
    }
}

fn read_lane(host: &dyn DerivedHost, data: u32, index: u64) -> Result<Value, Trap> {
    let bytes = host.arena().read(data, (index * LANE_BYTES) as usize, 8)?;
    let mut word = [0u8; 8];
    word.copy_from_slice(bytes);
    Ok(Value::Int(i128::from(u64::from_le_bytes(word))))
}

fn write_lane(host: &mut dyn DerivedHost, data: u32, index: u64, lane: u64) -> Result<(), Trap> {
    host.arena_mut()
        .write(data, (index * LANE_BYTES) as usize, &lane.to_le_bytes())
}

/// Move `count` lanes starting at `from` to `to`, inside the same block: the
/// `memmove` that `insert` and `remove` need, spelled with the arena's bounds.
fn move_lanes(
    host: &mut dyn DerivedHost,
    data: u32,
    from: u64,
    to: u64,
    count: u64,
) -> Result<(), Trap> {
    if count == 0 {
        return Ok(());
    }
    // One `memmove` inside the block: no temporary buffer, so a `push_front` of a
    // 40 000-element deque does not allocate 40 000 times (`Arena::move_within`).
    host.arena_mut().move_within(
        data,
        (from * LANE_BYTES) as usize,
        (to * LANE_BYTES) as usize,
        (count * LANE_BYTES) as usize,
    )
}

fn object_of(value: &Value, operation: &str) -> Result<u32, Trap> {
    match value {
        Value::Ptr(ptr) => Ok(*ptr),
        other => Err(Trap::Unsupported(format!(
            "`{operation}` needs a vector, got `{other:?}`"
        ))),
    }
}

/// Release an object of the `{len, cap, data}` shape that owns only its payload
/// block: an owned `String`, or a `Vec` whose elements are `Copy`.
fn free_payload_object(host: &mut dyn DerivedHost, object: u32) -> Result<(), Trap> {
    let data = read_u64(host, object, DATA_OFFSET)? as u32;
    if data != 0 {
        host.arena_mut().free(data)?;
        write_u64(host, object, DATA_OFFSET, 0)?;
    }
    host.arena_mut().free(object)
}

/// Release one element of a vector whose element kind is `kind`.
///
/// A `Value::Str`/`Value::Bytes` element is copy-valued bytes the walker carries
/// in the value, so it owns no allocation and leaking cannot happen here.
fn drop_element(host: &mut dyn DerivedHost, value: &Value, kind: u64) -> Result<(), Trap> {
    match value {
        Value::Ptr(object) => match kind {
            KIND_VEC => free_vector(host, *object),
            KIND_STRING => free_payload_object(host, *object),
            _ => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Release every live element of `object` and leave the block in place.
fn drop_elements(host: &mut dyn DerivedHost, object: u32) -> Result<(), Trap> {
    let kind = read_u64(host, object, KIND_OFFSET)?;
    if kind == KIND_COPY {
        return Ok(());
    }
    let elements = host.vector_elements(object).clone();
    for element in &elements {
        drop_element(host, element, kind)?;
    }
    host.vector_elements(object).clear();
    write_u64(host, object, LEN_OFFSET, 0)
}

/// Release a vector object: what its elements own, then the element block, then
/// the object itself. The order matters — the block is what the elements live
/// in, so reading an element after freeing the block would read freed memory.
fn free_vector(host: &mut dyn DerivedHost, object: u32) -> Result<(), Trap> {
    drop_elements(host, object)?;
    let data = read_u64(host, object, DATA_OFFSET)? as u32;
    if data != 0 {
        host.arena_mut().free(data)?;
        write_u64(host, object, DATA_OFFSET, 0)?;
    }
    host.drop_vector(object);
    host.arena_mut().free(object)
}

/// A deep copy of the vector object at `object` (`Vec::clone`, and the field
/// answer of a derived `Clone`): packed lanes copy block-for-block; table
/// elements copy by kind — `Copy` values as they stand, `String`/`Vec`
/// elements cloned recursively. Nominal elements never reach here: lowering
/// refuses them, because their clone is program glue the runtime cannot call
/// (the same wall `free` meets, DEVIATIONS D-01.2).
fn clone_vector(host: &mut dyn DerivedHost, object: u32) -> Result<u32, Trap> {
    let h = header(host, object)?;
    let kind = read_u64(host, object, KIND_OFFSET)?;
    let fresh = host.arena_mut().alloc(VECTOR_OBJECT_BYTES)?;
    for offset in [
        LEN_OFFSET,
        CAP_OFFSET,
        DATA_OFFSET,
        ELEM_SIZE_OFFSET,
        KIND_OFFSET,
    ] {
        write_u64(host, fresh, offset, 0)?;
    }
    write_u64(host, fresh, LEN_OFFSET, h.len)?;
    write_u64(host, fresh, CAP_OFFSET, h.cap)?;
    write_u64(host, fresh, ELEM_SIZE_OFFSET, h.elem_size)?;
    write_u64(host, fresh, KIND_OFFSET, kind)?;
    if h.cap > 0 {
        let data = host.arena_mut().alloc((h.cap * h.stride()) as usize)?;
        write_u64(host, fresh, DATA_OFFSET, u64::from(data))?;
        if h.packed() && h.len > 0 {
            let bytes = host
                .arena()
                .read(h.data, 0, (h.len * LANE_BYTES) as usize)?
                .to_vec();
            host.arena_mut().write(data, 0, &bytes)?;
        }
    }
    if h.packed() {
        host.vector_elements(fresh);
        return Ok(fresh);
    }
    let elements = host.vector_elements(object).clone();
    let mut cloned = Vec::with_capacity(elements.len());
    for element in &elements {
        cloned.push(match kind {
            KIND_COPY => element.clone(),
            KIND_STRING => match element {
                Value::Ptr(ptr) => Value::Ptr(crate::strbuf::clone_object(host, *ptr)?),
                other => {
                    return Err(Trap::Runtime(format!(
                        "vector `String` element is not an object: `{other:?}`"
                    )))
                }
            },
            KIND_VEC => match element {
                Value::Ptr(ptr) => Value::Ptr(clone_vector(host, *ptr)?),
                other => {
                    return Err(Trap::Runtime(format!(
                        "vector `Vec` element is not an object: `{other:?}`"
                    )))
                }
            },
            other => {
                return Err(Trap::Runtime(format!(
                    "vector clone of element kind {other} is not supported"
                )))
            }
        });
    }
    *host.vector_elements(fresh) = cloned;
    Ok(fresh)
}

/// Make room for one more element: the block is allocated on the first push and
/// doubled when it is full, like the C runtime does byte for byte.
///
/// The element size is a property of the static type, so the native runtime takes
/// it from the emitter and this one does not need it: the element is already a
/// value. The capacity still grows by elements, which is what `len == cap` has to
/// mean on both sides.
fn reserve_one(host: &mut dyn DerivedHost, object: u32, h: &mut Header) -> Result<(), Trap> {
    let size = h.stride();
    let len = h.len;
    let capacity = h.cap;
    if capacity == 0 {
        // The element block is allocated on the first push: an empty vector owns
        // nothing yet, exactly like the C runtime. The header is updated in step
        // with the object, because the caller writes the element through the
        // block it hands back — a stale `data` here was a write to offset 0.
        let data = host.arena_mut().alloc((MIN_CAPACITY * size) as usize)?;
        write_u64(host, object, CAP_OFFSET, MIN_CAPACITY)?;
        write_u64(host, object, DATA_OFFSET, u64::from(data))?;
        h.cap = MIN_CAPACITY;
        h.data = data;
    } else if len == capacity {
        let grown = capacity * 2;
        let old = h.data;
        let next = host.arena_mut().alloc((grown * size) as usize)?;
        if len != 0 {
            let bytes = host.arena().read(old, 0, (len * size) as usize)?.to_vec();
            host.arena_mut().write(next, 0, &bytes)?;
        }
        host.arena_mut().free(old)?;
        write_u64(host, object, CAP_OFFSET, grown)?;
        write_u64(host, object, DATA_OFFSET, u64::from(next))?;
        h.cap = grown;
        h.data = next;
    }
    Ok(())
}

/// The live length of the arena vector `object`: the `len` builtin's answer.
pub fn element_len(host: &dyn DerivedHost, object: u32) -> Result<Value, Trap> {
    let len = header(host, object)?.len;
    Ok(Value::Int(i128::from(len)))
}

/// The element at `index` of the arena vector `object`.
///
/// One function, two callers: the interpreter's `at` and the machine code's
/// inline read of the same builtin (`Machine::jit_call`). A second copy of the
/// bound would be a second answer for a read past the end, so there is one.
pub fn element_at(host: &mut dyn DerivedHost, object: u32, index: i128) -> Result<Value, Trap> {
    let h = header(host, object)?;
    let len = h.len as i128;
    if index < 0 || index >= len {
        return Err(Trap::OutOfBounds {
            offset: index as usize,
            len: len as usize,
        });
    }
    if h.packed() {
        return read_lane(host, h.data, index as u64);
    }
    let elements = host.vector_elements(object);
    elements
        .get(index as usize)
        .cloned()
        .ok_or(Trap::OutOfBounds {
            offset: index as usize,
            len: elements.len(),
        })
}

/// Execute one `__lat_vec_*` builtin.
pub fn execute(
    target: &str,
    args: &[Value],
    host: &mut dyn DerivedHost,
) -> Result<DerivedResult, Trap> {
    execute_typed(target, args, &[], host)
}

/// `execute` with the call's erased result types. Only `__lat_vec_data`
/// (D-123) needs them: materialising an unpacked vector's element block
/// encodes each element at the element type the annotation carries, and
/// the runtime's values alone do not name that type.
pub fn execute_typed(
    target: &str,
    args: &[Value],
    rets: &[LirTy],
    host: &mut dyn DerivedHost,
) -> Result<DerivedResult, Trap> {
    let operation = target
        .strip_prefix("__lat_vec_")
        .ok_or_else(|| Trap::Runtime(format!("malformed vector call `{target}`")))?;
    match operation {
        "new" => {
            require(args, 0, operation)?;
            let object = host.arena_mut().alloc(VECTOR_OBJECT_BYTES)?;
            for offset in [
                LEN_OFFSET,
                CAP_OFFSET,
                DATA_OFFSET,
                ELEM_SIZE_OFFSET,
                KIND_OFFSET,
            ] {
                write_u64(host, object, offset, 0)?;
            }
            host.vector_elements(object);
            Ok(DerivedResult::plain(Value::Ptr(object)))
        }
        "clone" => {
            require(args, 1, operation)?;
            let object = object_of(&args[0], operation)?;
            Ok(DerivedResult::plain(Value::Ptr(clone_vector(
                host, object,
            )?)))
        }
        "push" => {
            require(args, 2, operation)?;
            // A `Vec[u8]` produced by a compiler-generated traversal is the
            // copy-valued `Value::Bytes` (the walker carries bytes in the
            // value); appending to it stays copy-valued and is reported the
            // same way an arena vector reports its own update.
            if let Value::Bytes(bytes) = &args[0] {
                let mut grown = bytes.clone();
                match &args[1] {
                    Value::Int(i) => grown.push((*i & 0xff) as u8),
                    Value::Bool(b) => grown.push(u8::from(*b)),
                    other => {
                        return Err(Trap::Unsupported(format!(
                            "cannot append `{other:?}` to a byte vector"
                        )))
                    }
                }
                return Ok(DerivedResult::updated(0, Value::Bytes(grown), Value::Unit));
            }
            let object = object_of(&args[0], operation)?;
            let mut h = header(host, object)?;
            reserve_one(host, object, &mut h)?;
            let len = h.len;
            if h.packed() {
                // One store into the block: no `Value` is built, no table entry
                // is looked up, and nothing is cloned.
                let lane = lane_of(&args[1])?;
                write_lane(host, h.data, len, lane)?;
            } else {
                host.vector_elements(object).push(args[1].clone());
            }
            write_u64(host, object, LEN_OFFSET, len + 1)?;
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        // Insertion at an index — the front half of `VecDeque` (§12.2, D-01.3).
        // The tail moves up one slot, which is the same `memmove` the native
        // runtime does in the other direction for `remove`; `push_front` only
        // ever passes 0, and the bound is the fail-stop for a hand-written LIR.
        "insert" => {
            require(args, 3, operation)?;
            if matches!(&args[0], Value::Bytes(_)) {
                return Err(Trap::Unsupported(
                    "a byte vector has no insertion point".into(),
                ));
            }
            let object = object_of(&args[0], operation)?;
            let index = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`insert` needs an integer index".into()))?;
            let mut h = header(host, object)?;
            let len = h.len;
            if index < 0 || index as u64 > len {
                return Err(Trap::OutOfBounds {
                    offset: index.max(0) as usize,
                    len: len as usize,
                });
            }
            reserve_one(host, object, &mut h)?;
            if h.packed() {
                // The tail moves up one lane: the same `memmove` the native
                // runtime does, over the same eight-byte elements.
                let lane = lane_of(&args[2])?;
                move_lanes(
                    host,
                    h.data,
                    index as u64,
                    index as u64 + 1,
                    len - index as u64,
                )?;
                write_lane(host, h.data, index as u64, lane)?;
            } else {
                host.vector_elements(object)
                    .insert(index as usize, args[2].clone());
            }
            write_u64(host, object, LEN_OFFSET, len + 1)?;
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        "set" => {
            // The element write `xs[i] = e`. It exists so that an index
            // assignment is a store into the vector and not a rebuild of it: the
            // handle is the same object, and what the vector answers afterwards is
            // the new element. Bounds are checked exactly as `at` checks them, so
            // a write past the length traps instead of scribbling past the block.
            require(args, 3, operation)?;
            let index = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`set` needs an integer index".into()))?;
            match &args[0] {
                Value::Ptr(object) => {
                    let object = *object;
                    let h = header(host, object)?;
                    let len = h.len as i128;
                    if index < 0 || index >= len {
                        return Err(Trap::OutOfBounds {
                            offset: index as usize,
                            len: len as usize,
                        });
                    }
                    if h.packed() {
                        let lane = lane_of(&args[2])?;
                        write_lane(host, h.data, index as u64, lane)?;
                        return Ok(DerivedResult::plain(Value::Ptr(object)));
                    }
                    if read_u64(host, object, KIND_OFFSET)? != KIND_COPY {
                        // Replacing an element that owns a value has to release
                        // the old one first, and the runtime cannot call the
                        // program's `Free` glue. The front end refuses this in
                        // lowering; the check keeps a hand-written LIR from
                        // leaking silently.
                        return Err(Trap::Unsupported(
                            "an element that owns a value cannot be replaced through an index \
                             write: the runtime has no `Free` glue for it"
                                .into(),
                        ));
                    }
                    let element = args[2].clone();
                    let elements = host.vector_elements(object);
                    let Some(slot) = elements.get_mut(index as usize) else {
                        return Err(Trap::OutOfBounds {
                            offset: index as usize,
                            len: elements.len(),
                        });
                    };
                    *slot = element;
                    Ok(DerivedResult::plain(Value::Ptr(object)))
                }
                Value::Bytes(_) => Err(Trap::Unsupported(
                    "a copy-valued byte vector has no element to write: an index write is a \
                     derived update of the value, not a store into the arena"
                        .into(),
                )),
                other => Err(Trap::Unsupported(format!(
                    "`{other:?}` is not a vector value"
                ))),
            }
        }
        "at" => {
            require(args, 2, operation)?;
            let index = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`at` needs an integer index".into()))?;
            match &args[0] {
                Value::Ptr(object) => Ok(DerivedResult::plain(element_at(host, *object, index)?)),
                Value::Bytes(bytes) => {
                    // A negative index cannot select a byte, and `max(0)` keeps
                    // the offset reported by the trap non-negative.
                    let offset = index.max(0) as usize;
                    let Some(byte) = bytes.get(offset).copied() else {
                        return Err(Trap::OutOfBounds {
                            offset,
                            len: bytes.len(),
                        });
                    };
                    Ok(DerivedResult::plain(Value::Int(i128::from(byte))))
                }
                other => Err(Trap::Unsupported(format!(
                    "`{other:?}` is not a vector value"
                ))),
            }
        }
        // `__lat_vec_data(v)`: the element block behind the handle — the
        // base a slice view is taken over (D-123). A packed vector answers
        // its block (still null on an empty vector; a zero-length view
        // never dereferences it). An unpacked vector's elements are the
        // runtime's values, not bytes in a block, so the block is
        // materialised: each element encoded at the element type's stride
        // into a fresh allocation the view reads. The snapshot is never
        // freed — a slice value owns nothing to free it with — where the
        // native view aliases the block, so the legs agree on the bytes a
        // slice reads, not on what later mutation does to them. An
        // element with no byte image (a `Str`/`Bytes`/`Agg` value) refuses
        // honestly rather than viewing bytes that are not the elements.
        "data" => {
            require(args, 1, operation)?;
            if let Value::Bytes(bytes) = &args[0] {
                let ptr = host.arena_mut().alloc(bytes.len().max(1))?;
                host.arena_mut().write(ptr, 0, bytes)?;
                return Ok(DerivedResult::plain(Value::Ptr(ptr)));
            }
            let object = object_of(&args[0], operation)?;
            let h = header(host, object)?;
            if h.packed() {
                return Ok(DerivedResult::plain(Value::Ptr(h.data)));
            }
            // The annotation is a borrow of the element, which erases to
            // the element type itself for a scalar and to `Ptr` of it for
            // an aggregate — the same decoding the native `at` emission
            // spells (a `Ptr` to a non-aggregate *is* the element type).
            let elem = match rets.first() {
                Some(LirTy::Ptr { to, .. })
                    if matches!(**to, LirTy::Struct { .. } | LirTy::Arr { .. }) =>
                {
                    (**to).clone()
                }
                Some(other) => other.clone(),
                None => {
                    return Err(Trap::Unsupported(
                        "`__lat_vec_data` needs the element type (no result annotation)"
                            .to_string(),
                    ));
                }
            };
            let size = elem.size().unwrap_or(0) as usize;
            if size == 0 {
                return Err(Trap::Unsupported(format!(
                    "`__lat_vec_data` cannot materialise a zero-sized element ({elem:?})"
                )));
            }
            let elements = host.vector_elements(object).clone();
            let block = host.arena_mut().alloc(elements.len() * size)?;
            for (i, element) in elements.iter().enumerate() {
                let bytes = write_scalar(element, &elem, size).map_err(|e| {
                    Trap::Unsupported(format!(
                        "a slice of a table-backed vector cannot be materialised in the VM \
                         (D-123): element {i} has no byte image: {e:?}"
                    ))
                })?;
                host.arena_mut().write(block, i * size, &bytes)?;
            }
            Ok(DerivedResult::plain(Value::Ptr(block)))
        }
        // Order-preserving removal: the value leaves the table and the tail keeps
        // its order, which is what the native `memmove` does byte for byte.
        "remove" => {
            require(args, 2, operation)?;
            let index = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`remove` needs an integer index".into()))?;
            match &args[0] {
                Value::Ptr(object) => {
                    let object = *object;
                    let h = header(host, object)?;
                    let len = h.len as i128;
                    if index < 0 || index >= len {
                        return Err(Trap::OutOfBounds {
                            offset: index as usize,
                            len: len as usize,
                        });
                    }
                    let removed = if h.packed() {
                        let removed = read_lane(host, h.data, index as u64)?;
                        // The tail moves down one lane over the hole.
                        move_lanes(
                            host,
                            h.data,
                            index as u64 + 1,
                            index as u64,
                            len as u64 - index as u64 - 1,
                        )?;
                        removed
                    } else {
                        let elements = host.vector_elements(object);
                        let removed =
                            elements
                                .get(index as usize)
                                .cloned()
                                .ok_or(Trap::OutOfBounds {
                                    offset: index as usize,
                                    len: elements.len(),
                                })?;
                        elements.remove(index as usize);
                        removed
                    };
                    write_u64(host, object, LEN_OFFSET, (len - 1) as u64)?;
                    Ok(DerivedResult::plain(removed))
                }
                Value::Bytes(bytes) => {
                    let offset = index.max(0) as usize;
                    if offset >= bytes.len() {
                        return Err(Trap::OutOfBounds {
                            offset,
                            len: bytes.len(),
                        });
                    }
                    let mut shrunk = bytes.clone();
                    let removed = shrunk.remove(offset);
                    Ok(DerivedResult::updated(
                        0,
                        Value::Bytes(shrunk),
                        Value::Int(i128::from(removed)),
                    ))
                }
                other => Err(Trap::Unsupported(format!(
                    "`{other:?}` is not a vector value"
                ))),
            }
        }
        "at_last" => {
            require(args, 1, operation)?;
            match &args[0] {
                Value::Ptr(object) => {
                    let object = *object;
                    let h = header(host, object)?;
                    let len = h.len as i128;
                    if len == 0 {
                        return Err(Trap::OutOfBounds { offset: 0, len: 0 });
                    }
                    if h.packed() {
                        return Ok(DerivedResult::plain(read_lane(
                            host,
                            h.data,
                            len as u64 - 1,
                        )?));
                    }
                    let elements = host.vector_elements(object);
                    let value = elements.last().cloned().ok_or(Trap::OutOfBounds {
                        offset: (len - 1) as usize,
                        len: elements.len(),
                    })?;
                    Ok(DerivedResult::plain(value))
                }
                Value::Bytes(bytes) => match bytes.last() {
                    Some(byte) => Ok(DerivedResult::plain(Value::Int(i128::from(*byte)))),
                    None => Err(Trap::OutOfBounds { offset: 0, len: 0 }),
                },
                other => Err(Trap::Unsupported(format!(
                    "`{other:?}` is not a vector value"
                ))),
            }
        }
        "shrink" => {
            require(args, 1, operation)?;
            match &args[0] {
                Value::Ptr(object) => {
                    let object = *object;
                    let h = header(host, object)?;
                    let len = h.len;
                    if len == 0 {
                        return Err(Trap::Runtime("`pop` of an empty vector".into()));
                    }
                    write_u64(host, object, LEN_OFFSET, len - 1)?;
                    if !h.packed() {
                        // A packed vector owns nothing per element: dropping the
                        // length is the whole of `pop`.
                        host.vector_elements(object).pop();
                    }
                    Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
                }
                Value::Bytes(bytes) => {
                    let mut shrunk = bytes.clone();
                    shrunk.pop();
                    Ok(DerivedResult::updated(0, Value::Bytes(shrunk), Value::Unit))
                }
                other => Err(Trap::Unsupported(format!(
                    "`{other:?}` is not a vector value"
                ))),
            }
        }
        // The element width of a packed vector, written once by the front end from
        // the static element type. Eight is the only width the runtime knows: a
        // lane has to be one word to be one `load`, and every other element type
        // stays a value in the table.
        "lane" => {
            require(args, 2, operation)?;
            let object = object_of(&args[0], operation)?;
            let width = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`lane` needs an integer width".into()))?;
            if width != i128::from(LANE_BYTES) {
                return Err(Trap::Unsupported(format!(
                    "the packed lane width is {LANE_BYTES} bytes, not {width}"
                )));
            }
            if read_u64(host, object, LEN_OFFSET)? != 0 {
                return Err(Trap::Runtime(
                    "a vector's element width is fixed by the first push".into(),
                ));
            }
            write_u64(host, object, ELEM_SIZE_OFFSET, width as u64)?;
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        // What the elements own, written once by the front end from the static
        // element type: `0` `Copy`, `1` owned `String`, `2` owned `Vec`.
        "kind" => {
            require(args, 2, operation)?;
            let object = object_of(&args[0], operation)?;
            let kind = args[1]
                .as_int()
                .ok_or_else(|| Trap::Runtime("`kind` needs an integer kind".into()))?;
            write_u64(host, object, KIND_OFFSET, kind as u64)?;
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        "len" => {
            require(args, 1, operation)?;
            if let Value::Ptr(object) = &args[0] {
                return Ok(DerivedResult::plain(element_len(host, *object)?));
            }
            let len = match &args[0] {
                Value::Bytes(bytes) => bytes.len() as u64,
                other => {
                    return Err(Trap::Unsupported(format!(
                        "`{other:?}` is not a vector value"
                    )))
                }
            };
            Ok(DerivedResult::plain(Value::Int(i128::from(len))))
        }
        "clear" => {
            require(args, 1, operation)?;
            if matches!(&args[0], Value::Bytes(_)) {
                return Ok(DerivedResult::updated(
                    0,
                    Value::Bytes(Vec::new()),
                    Value::Unit,
                ));
            }
            let object = object_of(&args[0], operation)?;
            drop_elements(host, object)?;
            write_u64(host, object, LEN_OFFSET, 0)?;
            host.vector_elements(object).clear();
            Ok(DerivedResult::updated(0, Value::Ptr(object), Value::Unit))
        }
        "free" => {
            require(args, 1, operation)?;
            // A copy-valued vector owns nothing: the value is the storage.
            if matches!(&args[0], Value::Bytes(_)) {
                return Ok(DerivedResult::plain(Value::Unit));
            }
            let object = object_of(&args[0], operation)?;
            free_vector(host, object)?;
            Ok(DerivedResult::plain(Value::Unit))
        }
        other => Err(Trap::Runtime(format!(
            "unknown vector runtime operation `{other}`"
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::DerivedHost;
    use crate::machine::Arena;
    use std::collections::BTreeMap;

    struct Host {
        arena: Arena,
        vectors: BTreeMap<u32, Vec<Value>>,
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
        fn vector_elements(&mut self, object: u32) -> &mut Vec<Value> {
            self.vectors.entry(object).or_default()
        }
        fn drop_vector(&mut self, object: u32) {
            self.vectors.remove(&object);
        }
    }

    fn host() -> Host {
        Host {
            arena: Arena::new(1 << 16),
            vectors: BTreeMap::new(),
        }
    }

    fn new_vector(h: &mut Host) -> u32 {
        let DerivedResult { value, .. } = execute("__lat_vec_new", &[], h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("`Vec::new` is an object");
        };
        object
    }

    fn push(h: &mut Host, object: u32, value: i128) {
        execute(
            "__lat_vec_push",
            &[Value::Ptr(object), Value::Int(value)],
            h,
        )
        .unwrap();
    }

    fn len(h: &mut Host, object: u32) -> i128 {
        let DerivedResult { value, .. } =
            execute("__lat_vec_len", &[Value::Ptr(object)], h).unwrap();
        let Value::Int(len) = value else {
            panic!("a length");
        };
        len
    }

    /// A vector whose elements are packed lanes (`__lat_vec_lane`, DEVIATIONS
    /// D-98 step 3).
    /// The trap a call must produce; `DerivedResult` has no `Debug`, so
    /// `unwrap_err` is not available here.
    fn fails(result: Result<DerivedResult, Trap>) -> Trap {
        match result {
            Ok(_) => panic!("the call was supposed to trap"),
            Err(error) => error,
        }
    }

    fn packed_vector(h: &mut Host) -> u32 {
        let DerivedResult { value, .. } = execute("__lat_vec_new", &[], h).unwrap();
        let Value::Ptr(object) = value else {
            panic!("`Vec::new` is an object");
        };
        execute(
            "__lat_vec_lane",
            &[Value::Ptr(object), Value::Int(LANE_BYTES as i128)],
            h,
        )
        .unwrap();
        object
    }

    /// The lanes are in the block, in push order, and the runtime's table was
    /// never touched: that is the whole point of the representation — an element is
    /// one `load` at `data + i * 8`, not a `Value` in a side table.
    #[test]
    fn packed_lanes_keep_order_in_the_block() {
        let mut h = host();
        let object = packed_vector(&mut h);
        for value in 0..11 {
            push(&mut h, object, value);
        }
        assert_eq!(len(&mut h, object), 11);
        for value in 0..11 {
            assert_eq!(
                at(&mut h, object, value).unwrap(),
                Value::Int(value),
                "lane {value}"
            );
        }
        assert!(
            h.vector_elements(object).is_empty(),
            "a packed vector keeps nothing in the table"
        );
        // The block itself holds the lanes: eight bytes each, little-endian.
        let data = read_u64(&h, object, DATA_OFFSET).unwrap() as u32;
        let bytes = h.arena().read(data, 3 * 8, 8).unwrap().to_vec();
        assert_eq!(bytes, 3u64.to_le_bytes(), "lane 3 is the fourth word");
    }

    /// The bound is the same bound as the table path: past the end is a trap, and
    /// the reported length is the live length, not the capacity.
    #[test]
    fn packed_element_read_traps_past_the_end() {
        let mut h = host();
        let object = packed_vector(&mut h);
        push(&mut h, object, 7);
        for index in [-1i128, 1, 8] {
            let error = match execute(
                "__lat_vec_at",
                &[Value::Ptr(object), Value::Int(index)],
                &mut h,
            ) {
                Ok(_) => panic!("index {index} must trap"),
                Err(error) => error,
            };
            assert!(
                matches!(error, Trap::OutOfBounds { len: 1, .. }),
                "{index}: {error:?}"
            );
        }
    }

    /// A lane write is checked the same way and lands in the lane, not in a table.
    #[test]
    fn packed_write_lands_in_the_lane() {
        let mut h = host();
        let object = packed_vector(&mut h);
        push(&mut h, object, 1);
        push(&mut h, object, 2);
        execute(
            "__lat_vec_set",
            &[Value::Ptr(object), Value::Int(1), Value::Int(42)],
            &mut h,
        )
        .unwrap();
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(1));
        assert_eq!(at(&mut h, object, 1).unwrap(), Value::Int(42));
        let error = fails(execute(
            "__lat_vec_set",
            &[Value::Ptr(object), Value::Int(2), Value::Int(9)],
            &mut h,
        ));
        assert!(matches!(error, Trap::OutOfBounds { .. }), "{error:?}");
        assert_eq!(len(&mut h, object), 2);
    }

    /// `insert` and `remove` move the tail by `memmove` inside the block, so the
    /// order survives both, across the capacity boundary as well.
    #[test]
    fn packed_insert_and_remove_move_the_tail() {
        let mut h = host();
        let object = packed_vector(&mut h);
        for value in 0..9 {
            push(&mut h, object, value);
        }
        for (index, value) in [(0i128, 100i128), (5, 200), (10, 300), (0, 400)] {
            execute(
                "__lat_vec_insert",
                &[Value::Ptr(object), Value::Int(index), Value::Int(value)],
                &mut h,
            )
            .unwrap();
        }
        let want: Vec<i128> = vec![400, 100, 0, 1, 2, 3, 200, 4, 5, 6, 7, 300, 8];
        for (index, expected) in want.iter().enumerate() {
            assert_eq!(
                at(&mut h, object, index as i128).unwrap(),
                Value::Int(*expected),
                "after inserts, lane {index}"
            );
        }
        let DerivedResult { value, .. } = execute(
            "__lat_vec_remove",
            &[Value::Ptr(object), Value::Int(0)],
            &mut h,
        )
        .unwrap();
        assert_eq!(value, Value::Int(400), "the removed lane comes back");
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(100));
        assert_eq!(len(&mut h, object), 12);
    }

    /// `pop` drops the tail without touching a table, and `clear` empties the
    /// vector while keeping the block — the same contract the table path has.
    #[test]
    fn packed_pop_and_clear_keep_the_block() {
        let mut h = host();
        let object = packed_vector(&mut h);
        for value in 0..5 {
            push(&mut h, object, value);
        }
        let data = read_u64(&h, object, DATA_OFFSET).unwrap();
        execute("__lat_vec_shrink", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 4);
        assert_eq!(at(&mut h, object, 3).unwrap(), Value::Int(3));
        execute("__lat_vec_clear", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 0);
        assert_eq!(read_u64(&h, object, DATA_OFFSET).unwrap(), data);
        let error = fails(execute("__lat_vec_shrink", &[Value::Ptr(object)], &mut h));
        assert!(matches!(error, Trap::Runtime(_)), "{error:?}");
    }

    /// The width is fixed once and only eight bytes is a packed lane; a vector
    /// that already holds elements cannot change its element type.
    #[test]
    fn packed_width_is_fixed_by_the_static_element_type() {
        let mut h = host();
        let object = packed_vector(&mut h);
        let error = fails(execute(
            "__lat_vec_lane",
            &[Value::Ptr(object), Value::Int(4)],
            &mut h,
        ));
        assert!(matches!(error, Trap::Unsupported(_)), "{error:?}");
        push(&mut h, object, 1);
        let error = fails(execute(
            "__lat_vec_lane",
            &[Value::Ptr(object), Value::Int(LANE_BYTES as i128)],
            &mut h,
        ));
        assert!(matches!(error, Trap::Runtime(_)), "{error:?}");
    }

    /// A non-integer in a lane vector is refused, not narrowed: the static element
    /// type is `u64`, and a hand-written LIR that stores a `bool` there is a
    /// program this runtime will not guess about.
    #[test]
    fn packed_push_refuses_a_value_that_is_not_a_lane() {
        let mut h = host();
        let object = packed_vector(&mut h);
        let error = fails(execute(
            "__lat_vec_push",
            &[Value::Ptr(object), Value::Bool(true)],
            &mut h,
        ));
        assert!(matches!(error, Trap::Unsupported(_)), "{error:?}");
        assert_eq!(len(&mut h, object), 0, "the refused push changed nothing");
    }

    /// Elements come back in the order they were pushed, across the capacity
    /// boundary that makes the element block move.
    #[test]
    fn push_keeps_order_across_growth() {
        let mut h = host();
        let object = new_vector(&mut h);
        for value in 0..11 {
            push(&mut h, object, value);
        }
        assert_eq!(len(&mut h, object), 11);
        let elements = h.vector_elements(object).clone();
        assert_eq!(
            elements,
            (0..11).map(Value::Int).collect::<Vec<_>>(),
            "order survives reallocation"
        );
    }

    /// `insert` is the front half of `VecDeque` (D-01.3): the value lands at the
    /// index and the tail moves up, across the capacity boundary as well.
    #[test]
    fn insert_keeps_the_tail_in_order() {
        let mut h = host();
        let object = new_vector(&mut h);
        for value in 0..9 {
            push(&mut h, object, value);
        }
        // At the head, in the middle, at the last position, then at the head
        // again — the last one lands after the block has already grown.
        for (index, value) in [(0i128, 100i128), (5, 200), (10, 300), (0, 400)] {
            execute(
                "__lat_vec_insert",
                &[Value::Ptr(object), Value::Int(index), Value::Int(value)],
                &mut h,
            )
            .unwrap();
        }
        let elements = h.vector_elements(object).clone();
        assert_eq!(
            elements,
            [400, 100, 0, 1, 2, 3, 200, 4, 5, 6, 7, 300, 8]
                .into_iter()
                .map(Value::Int)
                .collect::<Vec<_>>(),
            "each insertion lands at its index"
        );
        assert_eq!(len(&mut h, object), 13);
    }

    /// An index past the live length is a trap, not a write into the block: the
    /// front end never passes one, and a hand-written LIR must not corrupt it.
    #[test]
    fn insert_past_the_end_traps() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 1);
        let error = match execute(
            "__lat_vec_insert",
            &[Value::Ptr(object), Value::Int(2), Value::Int(9)],
            &mut h,
        ) {
            Ok(_) => panic!("inserting past the end must trap"),
            Err(error) => error,
        };
        assert!(matches!(error, Trap::OutOfBounds { .. }), "{error:?}");
        assert_eq!(len(&mut h, object), 1);
    }

    /// The object address is stable; growth replaces only the element block.
    #[test]
    fn growth_reallocates_elements_only() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 1);
        let before = read_u64(&h, object, DATA_OFFSET).unwrap();
        for value in 2..10 {
            push(&mut h, object, value);
        }
        let after = read_u64(&h, object, DATA_OFFSET).unwrap();
        assert_ne!(before, after, "the element block moved");
        assert_eq!(len(&mut h, object), 9);
    }

    /// A vector of `Agg` elements holds values, not bytes: nested aggregates
    /// round-trip unchanged.
    #[test]
    fn aggregate_elements_round_trip() {
        let mut h = host();
        let object = new_vector(&mut h);
        let element = Value::Agg(vec![Value::Int(1), Value::Bool(true)]);
        execute(
            "__lat_vec_push",
            &[Value::Ptr(object), element.clone()],
            &mut h,
        )
        .unwrap();
        assert_eq!(h.vector_elements(object).clone(), vec![element]);
    }

    /// `clear` keeps the block and empties the vector.
    #[test]
    fn clear_empties_without_freeing_the_block() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 1);
        let data = read_u64(&h, object, DATA_OFFSET).unwrap();
        execute("__lat_vec_clear", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 0);
        assert_eq!(read_u64(&h, object, DATA_OFFSET).unwrap(), data);
        assert!(h.vector_elements(object).is_empty());
    }

    /// A copy-valued byte vector (the shape a compiler-generated traversal
    /// returns for `own Vec[u8]`) is accepted by every operation: `free` owns
    /// nothing, `len` counts bytes, and a push stays copy-valued.
    #[test]
    fn copy_valued_vectors_agree() {
        let mut h = host();
        let len = execute("__lat_vec_len", &[Value::Bytes(vec![1, 10, 20])], &mut h).unwrap();
        assert_eq!(len.value, Value::Int(3));
        let pushed = execute(
            "__lat_vec_push",
            &[Value::Bytes(vec![1]), Value::Int(258)],
            &mut h,
        )
        .unwrap();
        assert_eq!(
            pushed.update,
            Some((0, Value::Bytes(vec![1, 2]))),
            "a byte element keeps its low eight bits"
        );
        let cleared = execute("__lat_vec_clear", &[Value::Bytes(vec![1, 2])], &mut h).unwrap();
        assert_eq!(cleared.update, Some((0, Value::Bytes(Vec::new()))));
        // A copy-valued vector holds no allocation, so freeing it releases
        // nothing and must not trap.
        execute("__lat_vec_free", &[Value::Bytes(vec![1, 2])], &mut h).unwrap();
    }

    fn at(h: &mut Host, object: u32, index: i128) -> Result<Value, Trap> {
        execute("__lat_vec_at", &[Value::Ptr(object), Value::Int(index)], h).map(|r| r.value)
    }

    fn set(h: &mut Host, object: u32, index: i128, value: Value) -> Result<Value, Trap> {
        execute(
            "__lat_vec_set",
            &[Value::Ptr(object), Value::Int(index), value],
            h,
        )
        .map(|r| r.value)
    }

    fn at_last(h: &mut Host, object: u32) -> Result<Value, Trap> {
        execute("__lat_vec_at_last", &[Value::Ptr(object)], h).map(|r| r.value)
    }

    /// Element selection is bounds-checked: an in-range index answers the
    /// element, one at or past the length traps instead of reading the block.
    #[test]
    fn element_selection_is_bounds_checked() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 11);
        push(&mut h, object, 22);
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(11));
        assert_eq!(at(&mut h, object, 1).unwrap(), Value::Int(22));
        // The block has room for eight elements; `2` is past the length but
        // inside the allocation, and must still trap.
        assert!(matches!(
            at(&mut h, object, 2),
            Err(Trap::OutOfBounds { .. })
        ));
        assert!(matches!(
            at(&mut h, object, -1),
            Err(Trap::OutOfBounds { .. })
        ));
    }

    /// The element write stores into the live element and answers the handle it
    /// wrote through; the read afterwards sees the new value. The bounds are the
    /// read's bounds: a write past the length traps instead of scribbling past
    /// the block, and no index past the end ever grows the length.
    #[test]
    fn element_write_is_bounds_checked() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 11);
        push(&mut h, object, 22);
        assert_eq!(
            set(&mut h, object, 0, Value::Int(7)).unwrap(),
            Value::Ptr(object)
        );
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(7));
        assert_eq!(at(&mut h, object, 1).unwrap(), Value::Int(22));
        assert!(matches!(
            set(&mut h, object, 2, Value::Int(9)),
            Err(Trap::OutOfBounds { .. })
        ));
        assert!(matches!(
            set(&mut h, object, -1, Value::Int(9)),
            Err(Trap::OutOfBounds { .. })
        ));
        // A refused write leaves the block as it was.
        assert_eq!(at(&mut h, object, 1).unwrap(), Value::Int(22));
    }

    /// Replacing an element that owns a value is refused, not leaked (D-98).
    ///
    /// The store would have to release the element it overwrites, and that release
    /// is the *program's* for a nominal type — the runtime cannot call it. The
    /// front end refuses the program first; this is what keeps a hand-written LIR
    /// from writing over an owning element silently.
    #[test]
    fn element_write_refuses_an_owning_element() {
        let mut h = host();
        let object = new_vector(&mut h);
        kind(&mut h, object, KIND_STRING);
        push(&mut h, object, 11);
        assert!(matches!(
            set(&mut h, object, 0, Value::Int(9)),
            Err(Trap::Unsupported(_))
        ));
        // The refused store left the element alone.
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(11));
    }

    /// `at_last` reads the last live element and `shrink` drops the length,
    /// which is what `pop` lowers to; an empty vector traps on both.
    #[test]
    fn pop_reads_the_last_element_and_shrinks() {
        let mut h = host();
        let object = new_vector(&mut h);
        assert!(at_last(&mut h, object).is_err());
        push(&mut h, object, 5);
        push(&mut h, object, 6);
        assert_eq!(at_last(&mut h, object).unwrap(), Value::Int(6));
        execute("__lat_vec_shrink", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 1);
        assert_eq!(at_last(&mut h, object).unwrap(), Value::Int(5));
        execute("__lat_vec_shrink", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 0);
        assert!(h.vector_elements(object).is_empty());
        // Shrinking below zero is a trap, not a wrap-around length.
        assert!(execute("__lat_vec_shrink", &[Value::Ptr(object)], &mut h).is_err());
        // The block survives a full drain, so a refill reuses it.
        push(&mut h, object, 9);
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(9));
    }

    /// `remove` takes the element at an index and closes the gap, so the order of
    /// the survivors is the order they were pushed in.
    #[test]
    fn remove_preserves_the_order_of_the_survivors() {
        let mut h = host();
        let object = new_vector(&mut h);
        for value in 1..=5 {
            push(&mut h, object, value);
        }
        let removed = execute(
            "__lat_vec_remove",
            &[Value::Ptr(object), Value::Int(1)],
            &mut h,
        )
        .unwrap();
        assert_eq!(removed.value, Value::Int(2));
        assert_eq!(len(&mut h, object), 4);
        assert_eq!(at(&mut h, object, 0).unwrap(), Value::Int(1));
        assert_eq!(at(&mut h, object, 1).unwrap(), Value::Int(3));
        assert_eq!(at(&mut h, object, 3).unwrap(), Value::Int(5));
        // The first and the last index are legal; one past the end is not, and a
        // failed removal must leave the length alone.
        let first = execute(
            "__lat_vec_remove",
            &[Value::Ptr(object), Value::Int(0)],
            &mut h,
        )
        .unwrap();
        assert_eq!(first.value, Value::Int(1));
        let last = execute(
            "__lat_vec_remove",
            &[Value::Ptr(object), Value::Int(2)],
            &mut h,
        )
        .unwrap();
        assert_eq!(last.value, Value::Int(5));
        assert_eq!(len(&mut h, object), 2);
        assert!(matches!(
            execute(
                "__lat_vec_remove",
                &[Value::Ptr(object), Value::Int(2)],
                &mut h
            ),
            Err(Trap::OutOfBounds { .. })
        ));
        assert_eq!(len(&mut h, object), 2);
    }

    /// A copy-valued byte vector answers element reads without an object.
    #[test]
    fn copy_valued_element_selection() {
        let mut h = host();
        let value = execute(
            "__lat_vec_at",
            &[Value::Bytes(vec![4, 5, 6]), Value::Int(2)],
            &mut h,
        )
        .unwrap()
        .value;
        assert_eq!(value, Value::Int(6));
        assert!(execute(
            "__lat_vec_at",
            &[Value::Bytes(vec![4]), Value::Int(1)],
            &mut h
        )
        .is_err());
        let last = execute("__lat_vec_at_last", &[Value::Bytes(vec![4, 5])], &mut h)
            .unwrap()
            .value;
        assert_eq!(last, Value::Int(5));
    }

    /// An owned object of the `{len, cap, data, …}` shape: what `__lat_str_new`
    /// builds, and what an owning element points at.
    fn owning_object(h: &mut Host, len: u64) -> u32 {
        let object = h.arena.alloc(64).unwrap();
        let payload = h.arena.alloc(len.max(1) as usize).unwrap();
        write_u64(h, object, LEN_OFFSET, len).unwrap();
        write_u64(h, object, DATA_OFFSET, u64::from(payload)).unwrap();
        object
    }

    fn kind(h: &mut Host, object: u32, kind: u64) {
        execute(
            "__lat_vec_kind",
            &[Value::Ptr(object), Value::Int(i128::from(kind))],
            h,
        )
        .unwrap();
    }

    /// An owning element is released with the vector: object and payload alike,
    /// which a `Copy`-only runtime would have leaked. `live_blocks` is the arena's
    /// own count, so the assertion is about what actually happened, not about
    /// which operation was called.
    #[test]
    fn owning_elements_are_released() {
        let mut h = host();
        let object = new_vector(&mut h);
        kind(&mut h, object, KIND_STRING);
        for len in [3u64, 5] {
            let element = owning_object(&mut h, len);
            execute(
                "__lat_vec_push",
                &[Value::Ptr(object), Value::Ptr(element)],
                &mut h,
            )
            .unwrap();
        }
        // object + block + two elements + two payloads.
        assert_eq!(h.arena.live_blocks(), 6);
        execute("__lat_vec_free", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(h.arena.live_blocks(), 0, "nothing survived the free");
    }

    /// A `Vec` element is released by recursion: the nested vector's own kind says
    /// what it owns, so a `Vec[Vec[String]]` frees both levels.
    #[test]
    fn nested_owning_elements_recurse() {
        let mut h = host();
        let outer = new_vector(&mut h);
        kind(&mut h, outer, KIND_VEC);
        let inner = new_vector(&mut h);
        kind(&mut h, inner, KIND_STRING);
        let element = owning_object(&mut h, 4);
        execute(
            "__lat_vec_push",
            &[Value::Ptr(inner), Value::Ptr(element)],
            &mut h,
        )
        .unwrap();
        execute(
            "__lat_vec_push",
            &[Value::Ptr(outer), Value::Ptr(inner)],
            &mut h,
        )
        .unwrap();
        execute("__lat_vec_free", &[Value::Ptr(outer)], &mut h).unwrap();
        assert_eq!(h.arena.live_blocks(), 0, "both levels released");
    }

    /// `clear` releases the elements and keeps the block, so a refill does not
    /// have to allocate one — the same contract the `Copy` form has.
    #[test]
    fn clear_releases_owning_elements_and_keeps_the_block() {
        let mut h = host();
        let object = new_vector(&mut h);
        kind(&mut h, object, KIND_STRING);
        let element = owning_object(&mut h, 2);
        execute(
            "__lat_vec_push",
            &[Value::Ptr(object), Value::Ptr(element)],
            &mut h,
        )
        .unwrap();
        let data = read_u64(&h, object, DATA_OFFSET).unwrap();
        execute("__lat_vec_clear", &[Value::Ptr(object)], &mut h).unwrap();
        assert_eq!(len(&mut h, object), 0);
        assert_eq!(read_u64(&h, object, DATA_OFFSET).unwrap(), data);
        // The vector object and its block remain; the element and its payload are
        // gone.
        assert_eq!(h.arena.live_blocks(), 2);
    }

    /// `free` releases the element block and the object; a second free traps.
    #[test]
    fn free_releases_elements_and_object() {
        let mut h = host();
        let object = new_vector(&mut h);
        push(&mut h, object, 7);
        execute("__lat_vec_free", &[Value::Ptr(object)], &mut h).unwrap();
        assert!(!h.vectors.contains_key(&object));
        assert!(execute("__lat_vec_free", &[Value::Ptr(object)], &mut h).is_err());
    }
}
