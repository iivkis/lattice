//! The build driver: emit, verify, and (when the toolchain is there) compile
//! (§11.2). A missing toolchain is `E5005/BACKEND` — never a VM fallback.

use crate::emit::{emit_module, EmitOptions};
use crate::toolchain::{ToolKind, Toolchain};
use crate::verify::verify_ir;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_lir::lir::LirProgram;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

/// The optimiser level this backend asks clang for.
///
/// One place, because it is a property of the toolchain and not of a target:
/// every compiled artefact (executable, shared library, static archive,
/// freestanding object) is the same IR, so it deserves the same treatment.
/// `LlvmIr` never reaches clang and has no level of its own.
const OPT_LEVEL: &str = "-O2";

/// What to build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildTarget {
    /// `.ll` text only: no external tool needed.
    LlvmIr,
    /// A native executable (requires clang).
    Exe,
    /// A static archive (requires clang + ar).
    StaticLib,
    /// A shared library (requires clang).
    SharedLib,
    /// A freestanding object plus a C11 header (requires clang).
    FreestandingObj,
}

impl BuildTarget {
    pub fn needs_toolchain(self) -> bool {
        !matches!(self, BuildTarget::LlvmIr)
    }
    pub fn name(self) -> &'static str {
        match self {
            BuildTarget::LlvmIr => "llvm-ir",
            BuildTarget::Exe => "exe",
            BuildTarget::StaticLib => "a",
            BuildTarget::SharedLib => "so",
            BuildTarget::FreestandingObj => "o",
        }
    }
}

/// What a successful build produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Artifacts {
    pub ir: String,
    /// The path written, when a toolchain ran.
    pub output: Option<String>,
    /// The `opt -passes=verify` transcript, when `opt` was present.
    pub opt_verified: bool,
}

fn backend_error(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::Backend, Span::dummy(), msg).with_subcode("BACKEND")
}

/// Hosted allocation support linked into executables and shared libraries.
///
/// The first 64 bytes hold a private header; the returned pointer is another
/// 64-byte boundary, so both the header and the user allocation are aligned.
/// The header stores the byte length used by `lat_alloc_len`. `malloc` failure
/// is a fail-stop, never a null pointer that safe LIR subsequently dereferences.
/// Static libraries deliberately do not link this file: their C caller owns the
/// runtime ABI and may provide a different allocator.
const HOSTED_RUNTIME_C: &str = r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LAT_ALIGN 64u
#define LAT_HEADER_BYTES 64u
#define LAT_MAGIC UINT64_C(0x4c415454)
/* A string/bytes literal gets the same header in read-only storage; the magic
   says the object is not owned, so `lat_alloc_len` reads it and `lat_free`
   refuses to hand it to the allocator. */
#define LAT_MAGIC_STATIC UINT64_C(0x4c415453)

typedef struct {
  uint64_t len;
  uint64_t magic;
} LatHeader;

static void lat_oom(void) { abort(); }

void *lat_alloc(uint64_t n) {
  if (n == 0) n = 1;
  if (n > (uint64_t)(SIZE_MAX - LAT_HEADER_BYTES - (LAT_ALIGN - 1))) lat_oom();
  size_t total = (size_t)n + LAT_HEADER_BYTES;
  total = (total + (LAT_ALIGN - 1)) & ~(size_t)(LAT_ALIGN - 1);
  void *raw = aligned_alloc(LAT_ALIGN, total);
  if (raw == NULL) lat_oom();
  LatHeader *h = (LatHeader *)raw;
  h->len = n;
  h->magic = LAT_MAGIC;
  void *user = (char *)raw + LAT_HEADER_BYTES;
  memset(user, 0, (size_t)n);
  return user;
}

void lat_free(void *p) {
  if (p == NULL) return;
  LatHeader *h = (LatHeader *)((char *)p - LAT_HEADER_BYTES);
  /* A literal lives in read-only storage for the whole run, and it is shared by
     every use of the same payload, so freeing an `own` value initialized from
     one has nothing to release: the VM's copy-valued strings make it a no-op
     too. The object is never handed to the allocator. */
  if (h->magic == LAT_MAGIC_STATIC) return;
  if (h->magic != LAT_MAGIC) abort();
  h->magic = 0;
  free(h);
}

/* --- owned strings (§12.2 `String`) ------------------------------------
   A `String` is a 64-byte object at a stable address, so `push_str(&mut self)`
   never has to rebind its owner:

     offset 0 : u64 len      the current byte length
     offset 8 : u64 cap      the capacity of the byte block
     offset 16: u64 data     an ordinary allocation holding the bytes

   Growth reallocates the bytes and leaves the object where it is. The byte
   block's header length is kept equal to `len`, and `as_str` hands out that
   payload as a view, so the caller reads the count from the value instead of
   from an allocator header. */
/* A `&str`/`&[u8]` argument is a *view*: an address and a length, passed as two
   arguments. Nothing here reads a length header from borrowed bytes, because the
   producer of those bytes (a literal block, a `String` payload, or the inline
   bytes of a fixed-capacity buffer) keeps its length in a different place. */
typedef struct {
  const char *ptr;
  uint64_t len;
} LatView;

uint64_t lat_alloc_len(const void *p);

#define LAT_STRING_OBJECT 64u
#define LAT_STRING_MIN_CAPACITY 8u

static uint64_t *lat_str_fields(void *s) { return (uint64_t *)s; }
static void *lat_str_data(void *s) { return (void *)(uintptr_t)lat_str_fields(s)[2]; }

static void lat_str_len_set(void *data, uint64_t len) {
  if (data == NULL) return;
  LatHeader *h = (LatHeader *)((char *)data - LAT_HEADER_BYTES);
  if (h->magic != LAT_MAGIC) abort();
  h->len = len;
}

static void *lat_str_bytes(uint64_t capacity) {
  void *data = lat_alloc(capacity);
  lat_str_len_set(data, 0);
  return data;
}

void *lat_str_new(void) {
  void *s = lat_alloc(LAT_STRING_OBJECT);
  uint64_t *f = lat_str_fields(s);
  f[0] = 0;
  f[1] = LAT_STRING_MIN_CAPACITY;
  f[2] = (uint64_t)(uintptr_t)lat_str_bytes(LAT_STRING_MIN_CAPACITY);
  return s;
}

void *lat_str_from_str(const char *src, uint64_t len) {
  void *s = lat_alloc(LAT_STRING_OBJECT);
  uint64_t *f = lat_str_fields(s);
  uint64_t capacity = len < LAT_STRING_MIN_CAPACITY ? LAT_STRING_MIN_CAPACITY : len;
  void *data = lat_str_bytes(capacity);
  if (len != 0) memcpy(data, src, (size_t)len);
  lat_str_len_set(data, len);
  f[0] = len;
  f[1] = capacity;
  f[2] = (uint64_t)(uintptr_t)data;
  return s;
}

uint64_t lat_str_len(void *s) { return lat_str_fields(s)[0]; }

/* Codepoint count and decode for the text iterate form (§3.3). The bound a
   text loop counts against is codepoints, not bytes; the item and the cursor
   advance come from one decode packing `(code << 3) | width`, the same
   algorithm the VM's `strbuf::decode_at` implements. Continuation bytes are
   masked, not validated, and past the end the replacement char with width 1
   keeps the cursor moving: a text value is valid UTF-8 by construction, so
   this only ever answers for a lowering bug, as a defined value rather than
   a trap. */
uint64_t lat_str_char_count(const char *p, uint64_t n) {
  uint64_t count = 0;
  for (uint64_t i = 0; i < n; i++) {
    if (((unsigned char)p[i] & 0xC0) != 0x80) count++;
  }
  return count;
}

uint64_t lat_str_decode_at(const char *p, uint64_t n, uint64_t off) {
  if (off >= n) return ((uint64_t)0xFFFD << 3) | 1;
  unsigned char b0 = (unsigned char)p[off];
  uint64_t cp;
  uint64_t width;
  if (b0 < 0x80) { cp = b0; width = 1; }
  else if (b0 < 0xE0) { cp = b0 & 0x1F; width = 2; }
  else if (b0 < 0xF0) { cp = b0 & 0x0F; width = 3; }
  else { cp = b0 & 0x07; width = 4; }
  for (uint64_t k = 1; k < width; k++) {
    unsigned char b = off + k < n ? (unsigned char)p[off + k] : 0;
    cp = (cp << 6) | (uint64_t)(b & 0x3F);
  }
  return (cp << 3) | width;
}

/* `String::as_str()` (§12.2): the object's bytes as a view, so a caller reads
   the length from the value rather than from an allocator header. */
LatView lat_str_as_str(void *s) {
  LatView view;
  view.ptr = (const char *)lat_str_data(s);
  view.len = lat_str_fields(s)[0];
  return view;
}

/* `String::as_bytes()` (§12.2): the same view; the kind is in the static
   type, the bytes are the object's bytes either way. */
LatView lat_str_as_bytes(void *s) { return lat_str_as_str(s); }

/* `StringBuf[cap]::from_str`: the destination is a fixed-capacity block, so the
   bytes go `shift` bytes past its own length header and the answer is the copied
   length, or UINT64_MAX when the source does not fit. */
uint64_t lat_buf_from_str(void *base, uint64_t shift, uint64_t cap,
                          const char *src, uint64_t len) {
  if (len > cap) return UINT64_MAX;
  if (len != 0) memcpy((char *)base + shift, src, (size_t)len);
  return len;
}

/* `Display` for a fixed-capacity buffer: append `len` bytes from `(char*)base +
   shift`. Same growth rule as `lat_str_push`, with the source given explicitly
   instead of read from the appended object's header. */
void *lat_str_push_buf(void *s, void *base, uint64_t shift, uint64_t len) {
  uint64_t *f = lat_str_fields(s);
  uint64_t used = f[0];
  uint64_t capacity = f[1];
  void *data = lat_str_data(s);
  if (used + len > capacity) {
    uint64_t needed = used + len;
    uint64_t grown = capacity * 2 > needed ? capacity * 2 : needed;
    if (grown < LAT_STRING_MIN_CAPACITY) grown = LAT_STRING_MIN_CAPACITY;
    void *next = lat_str_bytes(grown);
    if (used != 0) memcpy(next, data, (size_t)used);
    lat_free(data);
    data = next;
    f[1] = grown;
    f[2] = (uint64_t)(uintptr_t)data;
  }
  if (len != 0) memcpy((char *)data + used, (char *)base + shift, (size_t)len);
  f[0] = used + len;
  lat_str_len_set(data, used + len);
  return s;
}

void *lat_str_push(void *s, const char *add, uint64_t extra) {
  uint64_t *f = lat_str_fields(s);
  uint64_t len = f[0];
  uint64_t capacity = f[1];
  void *data = lat_str_data(s);
  if (len + extra > capacity) {
    uint64_t needed = len + extra;
    uint64_t grown = capacity * 2 > needed ? capacity * 2 : needed;
    if (grown < LAT_STRING_MIN_CAPACITY) grown = LAT_STRING_MIN_CAPACITY;
    void *next = lat_str_bytes(grown);
    if (len != 0) memcpy(next, data, (size_t)len);
    lat_free(data);
    data = next;
    f[1] = grown;
    f[2] = (uint64_t)(uintptr_t)data;
  }
  if (extra != 0) memcpy((char *)data + len, add, (size_t)extra);
  len += extra;
  f[0] = len;
  lat_str_len_set(data, len);
  return s;
}

/* --- formatting one hole (§3.4, §12.2) ---------------------------------
   The typed holes of `format!` are rendered here and appended to the string
   being assembled, so the expansion needs no `Formatter` object to thread. The
   escaping rule of `{:?}` is fixed below and implemented identically by the VM
   (`strbuf.rs`): `\t`, `\r`, `\n`, `\\` and the quote character are escaped,
   every other byte below 0x20 and 0x7f become `\u{..}`, and every other byte —
   including the bytes of a non-ASCII code point — is copied through. */

static void lat_str_append(void *s, const char *bytes, uint64_t n) {
  uint64_t *f = lat_str_fields(s);
  uint64_t len = f[0];
  uint64_t capacity = f[1];
  void *data = lat_str_data(s);
  if (len + n > capacity) {
    uint64_t needed = len + n;
    uint64_t grown = capacity * 2 > needed ? capacity * 2 : needed;
    if (grown < LAT_STRING_MIN_CAPACITY) grown = LAT_STRING_MIN_CAPACITY;
    void *next = lat_str_bytes(grown);
    if (len != 0) memcpy(next, data, (size_t)len);
    lat_free(data);
    data = next;
    f[1] = grown;
    f[2] = (uint64_t)(uintptr_t)data;
  }
  if (n != 0) memcpy((char *)data + len, bytes, (size_t)n);
  len += n;
  f[0] = len;
  lat_str_len_set(data, len);
}

static void lat_str_append_escaped_byte(void *s, unsigned char c, char quote) {
  switch (c) {
    case '\t': lat_str_append(s, "\\t", 2); return;
    case '\r': lat_str_append(s, "\\r", 2); return;
    case '\n': lat_str_append(s, "\\n", 2); return;
    case '\\': lat_str_append(s, "\\\\", 2); return;
    default: break;
  }
  if (c == (unsigned char)quote) {
    char escaped[2];
    escaped[0] = '\\';
    escaped[1] = quote;
    lat_str_append(s, escaped, 2);
    return;
  }
  if (c < 0x20 || c == 0x7f) {
    char escaped[8];
    /* `\u{..}` with lowercase hex and no padding, exactly as the VM writes it. */
    static const char hex[] = "0123456789abcdef";
    char digits[4];
    int count = 0;
    unsigned value = c;
    do {
      digits[count++] = hex[value & 0xf];
      value >>= 4;
    } while (value != 0 && count < 4);
    int at = 0;
    escaped[at++] = '\\';
    escaped[at++] = 'u';
    escaped[at++] = '{';
    while (count > 0) escaped[at++] = digits[--count];
    escaped[at++] = '}';
    lat_str_append(s, escaped, (uint64_t)at);
    return;
  }
  char plain = (char)c;
  lat_str_append(s, &plain, 1);
}

static void lat_str_append_signed(void *s, long long v) {
  char buffer[32];
  int n = snprintf(buffer, sizeof buffer, "%lld", v);
  if (n > 0) lat_str_append(s, buffer, (uint64_t)n);
}

void lat_str_push_u64(void *s, uint64_t v, int64_t debug) {
  (void)debug; /* `{}` and `{:?}` of an integer are the same digits */
  char buffer[32];
  int n = snprintf(buffer, sizeof buffer, "%llu", (unsigned long long)v);
  if (n > 0) lat_str_append(s, buffer, (uint64_t)n);
}

void lat_str_push_i64(void *s, int64_t v, int64_t debug) {
  (void)debug;
  lat_str_append_signed(s, (long long)v);
}

void lat_str_push_bool(void *s, _Bool v, int64_t debug) {
  (void)debug;
  if (v != 0) {
    lat_str_append(s, "true", 4);
  } else {
    lat_str_append(s, "false", 5);
  }
}

void lat_str_push_char(void *s, uint32_t code, int64_t debug) {
  char utf8[4];
  int n = 0;
  if (code < 0x80) {
    utf8[n++] = (char)code;
  } else if (code < 0x800) {
    utf8[n++] = (char)(0xc0 | (code >> 6));
    utf8[n++] = (char)(0x80 | (code & 0x3f));
  } else if (code < 0x10000) {
    utf8[n++] = (char)(0xe0 | (code >> 12));
    utf8[n++] = (char)(0x80 | ((code >> 6) & 0x3f));
    utf8[n++] = (char)(0x80 | (code & 0x3f));
  } else {
    utf8[n++] = (char)(0xf0 | (code >> 18));
    utf8[n++] = (char)(0x80 | ((code >> 12) & 0x3f));
    utf8[n++] = (char)(0x80 | ((code >> 6) & 0x3f));
    utf8[n++] = (char)(0x80 | (code & 0x3f));
  }
  if (debug == 0) {
    lat_str_append(s, utf8, (uint64_t)n);
    return;
  }
  lat_str_append(s, "'", 1);
  for (int i = 0; i < n; i++) lat_str_append_escaped_byte(s, (unsigned char)utf8[i], '\'');
  lat_str_append(s, "'", 1);
}

void lat_str_push_debug(void *s, const char *src, uint64_t len) {
  const unsigned char *bytes = (const unsigned char *)src;
  lat_str_append(s, "\"", 1);
  for (uint64_t i = 0; i < len; i++) lat_str_append_escaped_byte(s, bytes[i], '"');
  lat_str_append(s, "\"", 1);
}

/* --- floats (§12.2: shortest round-trip) -------------------------------
   `Display` prints the shortest decimal that parses back to the identical
   value, never a trailing `.0` for integral values; `Debug` prints the same
   digits and makes sure a `.` or an exponent is present (`1.0`, `1e16`).
   Exponent form is used iff |x| >= 1e16 or 0 < |x| < 1e-4.

   The digits are found by widening the precision until the correctly-rounded
   decimal parses back to the value: at that precision the decimal *is* the
   shortest round-tripping one, because a shorter one would have matched
   earlier. The VM (`strbuf.rs`) runs the same loop with the same rounding, so
   the two executors cannot disagree about a digit. `inf`/`NaN` are not in
   §12.2's tables; they are printed the way the VM prints them. */
static void lat_str_append_float_digits(void *s, int negative, const char *digits,
                                        int ndigits, int exponent, int64_t debug) {
  char out[64];
  int at = 0;
  int exponent_form = exponent >= 16 || exponent <= -5;
  if (negative) out[at++] = '-';
  if (exponent_form) {
    out[at++] = digits[0];
    if (ndigits > 1) {
      out[at++] = '.';
      memcpy(out + at, digits + 1, (size_t)(ndigits - 1));
      at += ndigits - 1;
    }
    out[at++] = 'e';
    unsigned magnitude = (unsigned)(exponent < 0 ? -exponent : exponent);
    if (exponent < 0) out[at++] = '-';
    char reversed[8];
    int count = 0;
    do {
      reversed[count++] = (char)('0' + magnitude % 10);
      magnitude /= 10;
    } while (magnitude != 0);
    while (count > 0) out[at++] = reversed[--count];
  } else if (exponent >= 0) {
    int whole = exponent + 1;
    if (ndigits > whole) {
      memcpy(out + at, digits, (size_t)whole);
      at += whole;
      out[at++] = '.';
      memcpy(out + at, digits + whole, (size_t)(ndigits - whole));
      at += ndigits - whole;
    } else {
      memcpy(out + at, digits, (size_t)ndigits);
      at += ndigits;
      for (int i = ndigits; i < whole; i++) out[at++] = '0';
    }
  } else {
    out[at++] = '0';
    out[at++] = '.';
    for (int i = 0; i < -exponent - 1; i++) out[at++] = '0';
    memcpy(out + at, digits, (size_t)ndigits);
    at += ndigits;
  }
  /* `{:?}` must not print a bare integer: `2.0`, not `2` — but an exponent
     already marks the value as a float, so `1e16` stays `1e16`, not `1e16.0`. */
  if (debug != 0 && !exponent_form && memchr(out, '.', (size_t)at) == NULL) {
    out[at++] = '.';
    out[at++] = '0';
  }
  lat_str_append(s, out, (uint64_t)at);
}

static void lat_str_push_float(void *s, double value, int single, int64_t debug) {
  if (value != value) {
    lat_str_append(s, "NaN", 3);
    return;
  }
  /* The sign of a zero is not `value < 0`, so read it from the reciprocal. */
  int negative = (value < 0.0) || (value == 0.0 && 1.0 / value < 0.0);
  double magnitude = negative ? -value : value;
  /* `inf * 0` is a NaN; nothing finite survives that multiplication with a 0. */
  if (magnitude * 0.0 != 0.0) {
    lat_str_append(s, negative ? "-inf" : "inf", negative ? 4u : 3u);
    return;
  }
  int max_digits = single ? 9 : 17;
  char buffer[48];
  for (int precision = 1; precision <= max_digits; precision++) {
    int written = snprintf(buffer, sizeof buffer, "%.*e", precision - 1, magnitude);
    if (written <= 0) break;
    int round_trips = single ? (strtof(buffer, NULL) == (float)magnitude)
                             : (strtod(buffer, NULL) == magnitude);
    if (!round_trips) continue;
    char digits[24];
    int ndigits = 0;
    const char *cursor = buffer;
    while (*cursor != 'e' && *cursor != '\0') {
      if (*cursor >= '0' && *cursor <= '9') digits[ndigits++] = *cursor;
      cursor++;
    }
    /* A trailing zero would mean a shorter precision already matched. */
    while (ndigits > 1 && digits[ndigits - 1] == '0') ndigits--;
    int exponent = *cursor == 'e' ? atoi(cursor + 1) : 0;
    lat_str_append_float_digits(s, negative, digits, ndigits, exponent, debug);
    return;
  }
  /* 17 digits (`9` for `f32`) always round-trip; reaching here is a bug. */
  lat_str_append(s, "NaN", 3);
}

void lat_str_push_f64(void *s, double v, int64_t debug) { lat_str_push_float(s, v, 0, debug); }

void lat_str_push_f32(void *s, float v, int64_t debug) {
  lat_str_push_float(s, (double)v, 1, debug);
}

/* --- one write of a finished string (§12.2 `print!`) -------------------
   `fd` 1 is stdout, 2 is stderr. The capability is a compile-time certificate
   (`eff(stdio)` + reachable `&Cap[stdio]`, E3005) and a runtime grant
   (`--caps`, E8002); this is only the system call. */
void lat_io_write(void *s, int64_t fd) {
  uint64_t len = lat_str_fields(s)[0];
  void *data = lat_str_data(s);
  if (len == 0) return;
  FILE *stream = fd == 2 ? stderr : stdout;
  fwrite(data, 1, (size_t)len, stream);
  fflush(stream);
}

void lat_str_clear(void *s) {
  lat_str_fields(s)[0] = 0;
  lat_str_len_set(lat_str_data(s), 0);
}

void lat_str_free(void *s) {
  if (s == NULL) return;
  void *data = lat_str_data(s);
  if (data != NULL) lat_free(data);
  lat_free(s);
}

/* --- owned vectors (§12.2 `Vec[T]`) -------------------------------------
   The same shape as `String`, with the element size in the object:

     offset 0 : u64 len        number of live elements
     offset 8 : u64 cap        element capacity
     offset 16: u64 data       an ordinary allocation of `cap * elem_size` bytes
     offset 24: u64 elem_size  bytes per element, fixed by the first push

   `Vec::new` has no element to look at, so the size is recorded by the first
   `push` — the type is static, every push of one vector carries the same size,
   and the runtime checks that they agree instead of trusting them. A `Copy`
   element owns nothing, so `clear`/`free` release the block and never an
   element; a `String` or `Vec` element owns an object, so the `_owned` forms
   below release it first. A nominal element with its own `Free` impl is still
   refused by the front end: its drop glue would have to run in the program. */
#define LAT_VECTOR_OBJECT 64u
/* What the elements own, from the static element type: the same three values
   `lattice-vm`'s `vecbuf` uses (`KIND_COPY`, `KIND_STRING`, `KIND_VEC`). */
#define LAT_VECTOR_KIND_COPY 0u
#define LAT_VECTOR_MIN_CAPACITY 8u

static uint64_t *lat_vec_fields(void *v) { return (uint64_t *)v; }

void *lat_vec_new(void) {
  void *v = lat_alloc(LAT_VECTOR_OBJECT);
  uint64_t *f = lat_vec_fields(v);
  f[0] = 0;
  f[1] = 0;
  f[2] = 0;
  f[3] = 0;
  f[4] = 0;
  return v;
}

/* The element width of a packed vector (`u64` lanes), written once, right after
   `lat_vec_new`. Every element call carries its own width, so this records it the
   way the first push would and refuses a later disagreement: one vector, one
   element type, on both executors. */
void lat_vec_lane(void *v, uint64_t width) {
  uint64_t *f = lat_vec_fields(v);
  if (width == 0) abort();
  /* Nothing is recorded: the first push records the width *and* allocates the
     block, so writing `f[3]` here without `f[1]`/`f[2]` would leave a vector that
     believes its width is known and its capacity zero — the next push then grows a
     zero-capacity block and writes past it (a segfault, which this is the fix
     for). The call is a check: a vector that already holds elements cannot be
     told a different width. */
  if (f[3] != 0 && f[3] != width) abort(); /* one vector, one element type */
}

/* What the elements own, from the static element type: `0` `Copy`, `1` owned
   `String`, `2` owned `Vec`. Written once, right after `lat_vec_new`. */
void lat_vec_kind(void *v, uint64_t kind) {
  if (kind > 2) abort();
  lat_vec_fields(v)[4] = kind;
}

void lat_vec_push(void *v, const void *element, uint64_t elem_size) {
  uint64_t *f = lat_vec_fields(v);
  if (elem_size == 0) abort();
  if (f[3] == 0) {
    f[3] = elem_size;
    f[1] = LAT_VECTOR_MIN_CAPACITY;
    f[2] = (uint64_t)(uintptr_t)lat_alloc(f[1] * elem_size);
  } else if (f[3] != elem_size) {
    abort(); /* one vector, one element type */
  }
  if (f[0] == f[1]) {
    uint64_t grown = f[1] * 2;
    void *next = lat_alloc(grown * elem_size);
    memcpy(next, (void *)(uintptr_t)f[2], (size_t)(f[0] * elem_size));
    lat_free((void *)(uintptr_t)f[2]);
    f[2] = (uint64_t)(uintptr_t)next;
    f[1] = grown;
  }
  memcpy((char *)(uintptr_t)f[2] + (size_t)(f[0] * elem_size), element,
         (size_t)elem_size);
  f[0] += 1;
}

/* Insertion at an index — the front half of `VecDeque` (§12.2, D-01.3).
   `remove` in the other direction: the tail moves up one element, so the element
   is copied out of the way *first* — the source may point into the block the
   tail is about to move (`q.push_front(q.get(0)) of an aggregate), and the grow
   below may reallocate that block. The front end only reaches here with
   `index <= len`; the check is the fail-stop for a hand-written LIR. */
void lat_vec_insert(void *v, uint64_t index, const void *element,
                    uint64_t elem_size) {
  uint64_t *f = lat_vec_fields(v);
  if (elem_size == 0) abort();
  if (f[3] != 0 && f[3] != elem_size) abort(); /* one vector, one element type */
  if (index > f[0]) abort();
  void *copy = lat_alloc(elem_size);
  memcpy(copy, element, (size_t)elem_size);
  if (f[3] == 0) {
    f[3] = elem_size;
    f[1] = LAT_VECTOR_MIN_CAPACITY;
    f[2] = (uint64_t)(uintptr_t)lat_alloc(f[1] * elem_size);
  }
  if (f[0] == f[1]) {
    uint64_t grown = f[1] * 2;
    void *next = lat_alloc(grown * elem_size);
    memcpy(next, (void *)(uintptr_t)f[2], (size_t)(f[0] * elem_size));
    lat_free((void *)(uintptr_t)f[2]);
    f[2] = (uint64_t)(uintptr_t)next;
    f[1] = grown;
  }
  char *data = (char *)(uintptr_t)f[2];
  memmove(data + (size_t)((index + 1) * elem_size), data + (size_t)(index * elem_size),
          (size_t)((f[0] - index) * elem_size));
  memcpy(data + (size_t)(index * elem_size), copy, (size_t)elem_size);
  lat_free(copy);
  f[0] += 1;
}

/* The element write `xs[i] = e` (DEVIATIONS D-98). The front end only reaches
   here with `index < len` and an element that owns nothing; both checks are the
   fail-stop for a hand-written LIR, the same way `lat_vec_remove` refuses an index
   at the length. The element is copied in, so the source may be a stack slot or a
   field of an aggregate. */
void lat_vec_set(void *v, uint64_t index, const void *element, uint64_t elem_size) {
  uint64_t *f = lat_vec_fields(v);
  uint64_t size = f[3];
  if (size == 0 || elem_size != size) abort(); /* one vector, one element type */
  if (index >= f[0]) abort();
  if (f[4] != LAT_VECTOR_KIND_COPY) abort(); /* an owning element has glue */
  memcpy((char *)(uintptr_t)f[2] + (size_t)(index * size), element, (size_t)size);
}

uint64_t lat_vec_len(void *v) { return lat_vec_fields(v)[0]; }

/* Order-preserving removal: the element is copied out before the tail moves, so
   the caller's `out` slot never aliases the block it is about to overwrite. The
   front end only reaches here with `index < len`; the check is the fail-stop for
   a hand-written LIR, the same way `lat_vec_shrink` refuses to go below zero. */
void lat_vec_remove(void *v, uint64_t index, void *out) {
  uint64_t *f = lat_vec_fields(v);
  uint64_t size = f[3];
  if (size == 0 || index >= f[0]) abort();
  char *data = (char *)(uintptr_t)f[2];
  memcpy(out, data + (size_t)(index * size), (size_t)size);
  memmove(data + (size_t)(index * size), data + (size_t)((index + 1) * size),
          (size_t)((f[0] - index - 1) * size));
  f[0] -= 1;
}

/* `pop` reads the last element through `lat_vec_at` and then drops it: a `Copy`
   element is already spent once it is in the length-independent copy, so the
   block keeps the bytes and only the length moves. */
void lat_vec_shrink(void *v) {
  uint64_t *f = lat_vec_fields(v);
  if (f[0] == 0) abort();
  f[0] -= 1;
}

/* Declared here because `clear` and `free` release owning elements, and the
   release helper itself is defined below (it recurses through `lat_vec_free`). */
static void lat_vec_drop_elements(void *v);

void lat_vec_clear(void *v) {
  lat_vec_drop_elements(v);
  lat_vec_fields(v)[0] = 0;
}

void lat_vec_free(void *v) {
  if (v == NULL) return;
  /* The elements live in the block, so they are released before it. */
  lat_vec_drop_elements(v);
  void *data = (void *)(uintptr_t)lat_vec_fields(v)[2];
  if (data != NULL) lat_free(data);
  lat_free(v);
}

/* --- owning elements (§12.2, DEVIATIONS D-01.2) -------------------------
   Offset 32 of a vector object records what its elements own, written once by
   the front end from the static element type: `0` nothing (`Copy`), `1` an owned
   `String`, `2` an owned `Vec`. So the runtime releases elements without a
   callback into the program and without guessing from the bytes. A nominal
   element with its own `Free` impl is still refused by the front end: its drop
   glue lives in the program, not here. */
static void lat_drop_element(void *element, uint64_t kind) {
  if (element == NULL) return;
  if (kind == 2) {
    lat_vec_free(element);
    return;
  }
  /* `String` and `Vec` share the `{len, cap, data, …}` shape, so an owned
     `String` is its payload block at offset 16 and then the object. */
  void *data = (void *)(uintptr_t)((uint64_t *)element)[2];
  if (data != NULL) lat_free(data);
  lat_free(element);
}

/* Release every live element and leave the block in place: the `clear` half of
   `lat_vec_clear`, which the empty kind (`Copy` elements) skips. */
static void lat_vec_drop_elements(void *v) {
  uint64_t *f = lat_vec_fields(v);
  uint64_t kind = f[4];
  if (kind == 0) return;
  void **data = (void **)(uintptr_t)f[2];
  if (data != NULL) {
    for (uint64_t i = 0; i < f[0]; i++) lat_drop_element(data[i], kind);
  }
  f[0] = 0;
}

/* Two views compare by their bytes, the same rule the VM's `slice_cmp` follows:
   a shorter view that is a prefix of the longer one is smaller. */
int64_t lat_view_cmp(const char *a, uint64_t an, const char *b, uint64_t bn) {
  uint64_t shared = an < bn ? an : bn;
  if (shared != 0) {
    int order = memcmp(a, b, (size_t)shared);
    if (order != 0) return (int64_t)order;
  }
  if (an == bn) return 0;
  return an < bn ? -1 : 1;
}

uint64_t lat_alloc_len(const void *p) {
  if (p == NULL) abort();
  const LatHeader *h = (const LatHeader *)((const char *)p - LAT_HEADER_BYTES);
  /* Both an allocation and a literal carry a length, so `len` is one read. */
  if (h->magic != LAT_MAGIC && h->magic != LAT_MAGIC_STATIC) abort();
  return h->len;
}

/* --- segmented strands: bounded channels + the nursery scheduler ---
   The native leg of the D-104 poll protocol. The semantics mirror the VM
   driver (`Machine::run_stranded`/`poll_step`) term for term: a strand is
   one poll function ticked segment by segment; channels are driver-owned
   tables keyed by small integer handles; sleep registers on a virtual
   clock the scheduler jumps; a fully blocked scheduler is a deadlock.
   Values cross between strands as raw bytes (the queue stores
   length-prefixed element images), which is exactly the representation the
   emitter packs into its buffers. */

typedef int (*LatTick)(void *state, void *args, void *out, void *yielded);
enum {
  LAT_POLL_READY = 0, /* tick completed: `out` holds the results */
  LAT_POLL_PENDING = 1, /* tick cut a segment: pend globals say why */
  LAT_POLL_YIELDED = 2 /* stream yield: `yielded` holds [u64 len][values] */
};
enum {
  LAT_PEND_NONE = 0, /* runnable now (fresh, or a slice-like cut) */
  LAT_PEND_SLEEP = 1, /* wake at `pend_a` (virtual ns) */
  LAT_PEND_CHAN = 2, /* `pend_a` = channel id, `pend_b` = 1 for send */
  LAT_PEND_JOIN = 3, /* `pend_a` = task id in the current nursery */
  LAT_PEND_YIELDBREAK = 4 /* just yielded: runnable, but offer the turn */
};

static void lat_oom2(void) { abort(); }
static void *lat_xmalloc(uint64_t n) {
  void *p = malloc(n ? (size_t)n : 1);
  if (p == NULL) lat_oom2();
  return p;
}
static void *lat_xcalloc(uint64_t n) {
  void *p = calloc(1, n ? (size_t)n : 1);
  if (p == NULL) lat_oom2();
  return p;
}
static void *lat_xrealloc(void *p, uint64_t n) {
  void *q = realloc(p, n ? (size_t)n : 1);
  if (q == NULL) lat_oom2();
  return q;
}

/* The virtual clock (D-104): sleep wakeups are instants on it, and the
   scheduler jumps it to the earliest pending wake when nothing else can
   run, exactly as the VM driver does. Wall time never enters. */
static uint64_t lat_vnow_ns;
/* Why the current tick stopped, set by the blocking primitives before the
   segment cut that ends the tick (the VM's `pending_*` fields). */
static int lat_pend_kind;
static uint64_t lat_pend_a;
static int lat_pend_b;

typedef struct {
  uint64_t cap; /* element capacity (SPEC §4.6.4) */
  uint64_t count; /* live elements */
  uint64_t senders; /* live Sender handles */
  int receiver_alive;
  unsigned char *buf; /* [u64 len][bytes] elements, FIFO */
  uint64_t len;
  uint64_t buf_cap;
} LatChan;
static LatChan *lat_chans;
static uint64_t lat_chans_len;
static uint64_t lat_chans_cap;

static LatChan *lat_chan_get(int64_t id) {
  if (id < 0 || (uint64_t)id >= lat_chans_len) return NULL;
  return &lat_chans[(uint64_t)id];
}

static void lat_chan_reserve(LatChan *c, uint64_t extra) {
  if (c->len + extra <= c->buf_cap) return;
  uint64_t nc = c->buf_cap ? c->buf_cap : 256;
  while (nc < c->len + extra) nc *= 2;
  c->buf = (unsigned char *)lat_xrealloc(c->buf, nc);
  c->buf_cap = nc;
}

static void lat_chan_push(LatChan *c, const void *val, uint64_t n) {
  lat_chan_reserve(c, 8 + n);
  uint64_t hdr = n;
  memcpy(c->buf + c->len, &hdr, 8);
  if (n) memcpy(c->buf + c->len + 8, val, (size_t)n);
  c->len += 8 + n;
  c->count += 1;
}

/* Pop the front element image into `out` (caller sized it for the element
   type; a mismatch means the checked program lied, so refuse loudly). */
static void lat_chan_pop(LatChan *c, void *out, uint64_t cap) {
  uint64_t n;
  memcpy(&n, c->buf, 8);
  if (n > cap) abort();
  if (n) memcpy(out, c->buf + 8, (size_t)n);
  uint64_t rest = c->len - (8 + n);
  if (rest) memmove(c->buf, c->buf + 8 + n, (size_t)rest);
  c->len = rest;
  c->count -= 1;
}

int64_t lat_chan_bounded(uint64_t cap) {
  if (lat_chans_len == lat_chans_cap) {
    lat_chans_cap = lat_chans_cap ? lat_chans_cap * 2 : 16;
    lat_chans = (LatChan *)lat_xrealloc(lat_chans, lat_chans_cap * sizeof(LatChan));
  }
  LatChan *c = &lat_chans[lat_chans_len];
  memset(c, 0, sizeof(*c));
  c->cap = cap;
  c->senders = 1;
  c->receiver_alive = 1;
  return (int64_t)lat_chans_len++;
}

/* 0 = sent, 1 = pending (blocking only), 2 = closed, 3 = full (try only). */
int lat_chan_send(int64_t id, const void *val, uint64_t len, int blocking) {
  LatChan *c = lat_chan_get(id);
  if (c == NULL || !c->receiver_alive) return 2;
  if (c->count < c->cap) {
    lat_chan_push(c, val, len);
    return 0;
  }
  if (blocking) {
    lat_pend_kind = LAT_PEND_CHAN;
    lat_pend_a = (uint64_t)id;
    lat_pend_b = 1;
    return 1;
  }
  return 3;
}

/* 0 = got (image copied to `out`), 1 = pending (blocking only), 2 = none. */
int lat_chan_recv(int64_t id, void *out, uint64_t cap, int blocking) {
  LatChan *c = lat_chan_get(id);
  if (c == NULL) return 2;
  if (c->count > 0) {
    lat_chan_pop(c, out, cap);
    return 0;
  }
  if (c->senders == 0 || !c->receiver_alive) return 2;
  if (blocking) {
    lat_pend_kind = LAT_PEND_CHAN;
    lat_pend_a = (uint64_t)id;
    lat_pend_b = 0;
    return 1;
  }
  return 2;
}

void lat_chan_clone_tx(int64_t id) {
  LatChan *c = lat_chan_get(id);
  if (c) c->senders += 1;
}

void lat_chan_close_tx(int64_t id) {
  LatChan *c = lat_chan_get(id);
  if (c && c->senders) c->senders -= 1;
}

void lat_chan_close_rx(int64_t id) {
  LatChan *c = lat_chan_get(id);
  if (c) {
    c->receiver_alive = 0;
    c->len = 0;
    c->count = 0;
  }
}

/* Whether a strand blocked on channel `id` could progress now (the VM's
   `chan_wakeable`). A vanished channel cannot block forever. */
static int lat_chan_wakeable(int64_t id, int is_send) {
  LatChan *c = lat_chan_get(id);
  if (c == NULL) return 1;
  if (is_send) return !c->receiver_alive || c->count < c->cap;
  return c->count > 0 || c->senders == 0 || !c->receiver_alive;
}

void lat_sleep_ns(uint64_t ns) {
  lat_pend_kind = LAT_PEND_SLEEP;
  lat_pend_a = lat_vnow_ns + ns;
  lat_pend_b = 0;
}

/* --- nursery strands ----------------------------------------------------
   One nursery level of tasks over a body strand, driven round-robin in
   spawn order (body first by convention), virtual-clock jumps to the
   earliest sleep wake, deterministic deadlock abort. This mirrors
   `Machine::run_stranded` so both legs interleave identically. */
typedef struct LatStrand {
  LatTick tick;
  void *state; /* poll state image (owned for spawned tasks) */
  void *args; /* packed arguments (owned for spawned tasks) */
  void *out; /* packed results (owned for spawned tasks) */
  void *yielded; /* [u64 len][values] (owned for spawned tasks) */
  uint64_t out_size;
  int64_t pump_tx; /* channel this pump strand feeds, or -1 */
  unsigned char *pending_yield;
  uint64_t pending_yield_len;
  int has_pending_yield;
  int done;
  int pend_kind;
  uint64_t pend_a;
  int pend_b;
} LatStrand;

typedef struct {
  LatStrand **tasks;
  uint64_t ntasks;
  uint64_t cap;
} LatFrame;
static LatFrame *lat_frames;
static uint64_t lat_frames_len;
static uint64_t lat_frames_cap;

static LatFrame *lat_top_frame(void) {
  return lat_frames_len ? &lat_frames[lat_frames_len - 1] : NULL;
}

static void lat_strand_free(LatStrand *s) {
  if (s == NULL) return;
  free(s->state);
  free(s->args);
  free(s->out);
  free(s->yielded);
  free(s->pending_yield);
  free(s);
}

int64_t lat_nursery_enter(void) {
  if (lat_frames_len == lat_frames_cap) {
    lat_frames_cap = lat_frames_cap ? lat_frames_cap * 2 : 8;
    lat_frames = (LatFrame *)lat_xrealloc(lat_frames, lat_frames_cap * sizeof(LatFrame));
  }
  LatFrame *f = &lat_frames[lat_frames_len];
  memset(f, 0, sizeof(*f));
  lat_frames_len += 1;
  return (int64_t)(lat_frames_len - 1);
}

void lat_nursery_exit(void) {
  if (lat_frames_len == 0) return;
  lat_frames_len -= 1;
  LatFrame *f = &lat_frames[lat_frames_len];
  for (uint64_t i = 0; i < f->ntasks; i++) lat_strand_free(f->tasks[i]);
  free(f->tasks);
  memset(f, 0, sizeof(*f));
}

/* Spawn a task (or pump, when `pump_tx` >= 0) strand into the current
   nursery. Argument/result/state images are copied into strand-owned
   storage: the spawning tick's stack dies when it pends. */
int64_t lat_nursery_spawn(LatTick tick, const void *args, uint64_t args_size,
                          uint64_t out_size, uint64_t yielded_size,
                          uint64_t state_size, int64_t pump_tx) {
  LatFrame *fr = lat_top_frame();
  if (fr == NULL) {
    fprintf(stderr, "lat: nursery.spawn outside a `task::scope` (D-104)\n");
    abort();
  }
  LatStrand *s = (LatStrand *)lat_xcalloc(sizeof(LatStrand));
  s->tick = tick;
  s->pump_tx = pump_tx;
  s->out_size = out_size;
  s->state = lat_xmalloc(state_size ? state_size : 8);
  memset(s->state, 0, (size_t)(state_size ? state_size : 8));
  s->args = lat_xmalloc(args_size ? args_size : 8);
  if (args_size) memcpy(s->args, args, (size_t)args_size);
  s->out = lat_xmalloc(out_size ? out_size : 8);
  memset(s->out, 0, (size_t)(out_size ? out_size : 8));
  s->yielded = lat_xmalloc(yielded_size ? yielded_size : 8);
  memset(s->yielded, 0, (size_t)(yielded_size ? yielded_size : 8));
  s->pend_kind = LAT_PEND_NONE;
  if (fr->ntasks == fr->cap) {
    fr->cap = fr->cap ? fr->cap * 2 : 8;
    fr->tasks = (LatStrand **)lat_xrealloc(fr->tasks, fr->cap * sizeof(LatStrand *));
  }
  uint64_t id = fr->ntasks;
  fr->tasks[fr->ntasks++] = s;
  return (int64_t)id;
}

/* 0 = ready (result image copied to `out`), 1 = pending. */
int lat_nursery_join(int64_t id, void *out, uint64_t len) {
  LatFrame *fr = lat_top_frame();
  if (fr == NULL || id < 0 || (uint64_t)id >= fr->ntasks || fr->tasks[(uint64_t)id] == NULL) {
    fprintf(stderr, "lat: nursery.join of unknown task %lld (D-104)\n", (long long)id);
    abort();
  }
  LatStrand *s = fr->tasks[(uint64_t)id];
  if (s->done) {
    uint64_t n = len < s->out_size ? len : s->out_size;
    if (n) memcpy(out, s->out, (size_t)n);
    return 0;
  }
  lat_pend_kind = LAT_PEND_JOIN;
  lat_pend_a = (uint64_t)id;
  lat_pend_b = 0;
  return 1;
}

static int lat_strand_runnable(LatStrand *s, LatFrame *fr) {
  if (s->done) return 0;
  switch (s->pend_kind) {
  case LAT_PEND_NONE:
  case LAT_PEND_YIELDBREAK:
    return 1;
  case LAT_PEND_SLEEP:
    return s->pend_a <= lat_vnow_ns;
  case LAT_PEND_CHAN:
    return lat_chan_wakeable((int64_t)s->pend_a, s->pend_b);
  case LAT_PEND_JOIN:
    return fr != NULL && s->pend_a < fr->ntasks && fr->tasks[s->pend_a] != NULL &&
           fr->tasks[s->pend_a]->done;
  default:
    return 1;
  }
}

/* The next runnable strand after `current` (-1 = body, >= 0 = task id), or
   -2 when none is runnable. Mirrors `Machine::next_runnable`. */
static int64_t lat_next_runnable(LatStrand *body, int64_t current) {
  LatFrame *fr = lat_top_frame();
  uint64_t n = fr ? fr->ntasks : 0;
  uint64_t total = n + 1;
  uint64_t after = current < 0 ? 0 : (uint64_t)current + 1;
  for (uint64_t k = 1; k <= total; k++) {
    uint64_t slot = (after + k) % total;
    LatStrand *cand = slot == 0 ? body : fr->tasks[slot - 1];
    if (cand && lat_strand_runnable(cand, fr)) return slot == 0 ? -1 : (int64_t)(slot - 1);
  }
  return -2;
}

static int lat_earliest_sleep(LatStrand *body, uint64_t *wake) {
  int found = 0;
  uint64_t best = 0;
  if (!body->done && body->pend_kind == LAT_PEND_SLEEP) {
    best = body->pend_a;
    found = 1;
  }
  LatFrame *fr = lat_top_frame();
  if (fr) {
    for (uint64_t i = 0; i < fr->ntasks; i++) {
      LatStrand *s = fr->tasks[i];
      if (s && !s->done && s->pend_kind == LAT_PEND_SLEEP && (!found || s->pend_a < best)) {
        best = s->pend_a;
        found = 1;
      }
    }
  }
  if (found) *wake = best;
  return found;
}

static int lat_nursery_has_unfinished(void) {
  LatFrame *fr = lat_top_frame();
  if (fr == NULL) return 0;
  for (uint64_t i = 0; i < fr->ntasks; i++) {
    if (fr->tasks[i] && !fr->tasks[i]->done) return 1;
  }
  return 0;
}

static void lat_describe_pend(char *buf, size_t cap, const char *who, LatStrand *s) {
  char tmp[96];
  size_t used = strlen(buf);
  if (used >= cap) return;
  switch (s->pend_kind) {
  case LAT_PEND_CHAN:
    snprintf(tmp, sizeof(tmp), "%s blocked on channel %llu (%s)", who,
             (unsigned long long)s->pend_a, s->pend_b ? "send" : "recv");
    break;
  case LAT_PEND_JOIN:
    snprintf(tmp, sizeof(tmp), "%s blocked joining task %llu", who,
             (unsigned long long)s->pend_a);
    break;
  case LAT_PEND_SLEEP:
    snprintf(tmp, sizeof(tmp), "%s sleeping until %lluns", who,
             (unsigned long long)s->pend_a);
    break;
  case LAT_PEND_YIELDBREAK:
    snprintf(tmp, sizeof(tmp), "%s yielded", who);
    break;
  default:
    snprintf(tmp, sizeof(tmp), "%s runnable", who);
    break;
  }
  snprintf(buf + used, cap - used, "%s%s", used ? ", " : "", tmp);
}

static void lat_deadlock_abort(LatStrand *body) {
  char buf[1024];
  buf[0] = 0;
  lat_describe_pend(buf, sizeof(buf), "body", body);
  LatFrame *fr = lat_top_frame();
  if (fr) {
    for (uint64_t i = 0; i < fr->ntasks; i++) {
      if (fr->tasks[i]) {
        char who[32];
        snprintf(who, sizeof(who), "task %llu", (unsigned long long)i);
        lat_describe_pend(buf, sizeof(buf), who, fr->tasks[i]);
      }
    }
  }
  fprintf(stderr,
          "lat: deadlock: every strand is blocked (%s) with nothing able to wake it (D-104)\n",
          buf);
  abort();
}

/* One segment of one strand. Returns 1 when the strand finished (its
   `out` image holds the results), 0 while it lives. Mirrors
   `Machine::poll_step`, pump handling included. */
static int lat_tick_strand(LatStrand *s) {
  if (s->has_pending_yield) {
    /* Woken because the channel may have room: complete the parked send
       before the stream resumes. */
    LatChan *c = lat_chan_get(s->pump_tx);
    int alive = c != NULL && c->receiver_alive;
    int fits = c != NULL && c->count < c->cap;
    if (!alive) {
      uint64_t n = s->pending_yield_len < s->out_size ? s->pending_yield_len : s->out_size;
      if (n) memcpy(s->out, s->pending_yield, (size_t)n);
      s->done = 1;
      s->pend_kind = LAT_PEND_NONE;
      free(s->pending_yield);
      s->pending_yield = NULL;
      s->has_pending_yield = 0;
      return 1;
    }
    if (fits) {
      lat_chan_push(c, s->pending_yield, s->pending_yield_len);
      free(s->pending_yield);
      s->pending_yield = NULL;
      s->has_pending_yield = 0;
    } else {
      s->pend_kind = LAT_PEND_CHAN;
      s->pend_a = (uint64_t)s->pump_tx;
      s->pend_b = 1;
      return 0;
    }
  }
  lat_pend_kind = LAT_PEND_NONE;
  lat_pend_a = 0;
  lat_pend_b = 0;
  int code = s->tick(s->state, s->args, s->out, s->yielded);
  if (code == LAT_POLL_READY) {
    s->done = 1;
    s->pend_kind = LAT_PEND_NONE;
    if (s->pump_tx >= 0) {
      /* Stream `stop`: the pump's last act closes its channel. */
      LatChan *c = lat_chan_get(s->pump_tx);
      if (c && c->senders) c->senders -= 1;
    }
    return 1;
  }
  if (code == LAT_POLL_YIELDED && s->pump_tx >= 0) {
    uint64_t ylen;
    memcpy(&ylen, s->yielded, 8);
    unsigned char *yv = (unsigned char *)s->yielded + 8;
    LatChan *c = lat_chan_get(s->pump_tx);
    if (c == NULL || !c->receiver_alive) {
      /* Closed receiver: the undeliverable value is the join result. */
      uint64_t n = ylen < s->out_size ? ylen : s->out_size;
      if (n) memcpy(s->out, yv, (size_t)n);
      s->done = 1;
      s->pend_kind = LAT_PEND_NONE;
      return 1;
    }
    if (c->count < c->cap) {
      lat_chan_push(c, yv, ylen);
      s->pend_kind = LAT_PEND_YIELDBREAK;
      return 0;
    }
    s->pending_yield = (unsigned char *)lat_xmalloc(ylen ? ylen : 1);
    if (ylen) memcpy(s->pending_yield, yv, (size_t)ylen);
    s->pending_yield_len = ylen;
    s->has_pending_yield = 1;
    s->pend_kind = LAT_PEND_CHAN;
    s->pend_a = (uint64_t)s->pump_tx;
    s->pend_b = 1;
    return 0;
  }
  /* A segment cut (or a yield with no pump to feed: resume, discard). */
  s->pend_kind = lat_pend_kind;
  s->pend_a = lat_pend_a;
  s->pend_b = lat_pend_b;
  return 0;
}

/* Drive one poll function (the body strand) and its nursery to completion:
   the native `Machine::call` on an `is_poll` function. Returns when the
   body finished; aborts on deadlock or budget exhaustion, with the same
   determinism the VM driver has. */
void lat_run_poll(LatTick tick, void *state, void *args, void *out, void *yielded) {
  LatStrand body;
  memset(&body, 0, sizeof(body));
  body.tick = tick;
  body.state = state;
  body.args = args;
  body.out = out;
  body.yielded = yielded;
  body.pump_tx = -1;
  uint64_t segments = 0;
  int64_t current = -1;
  int body_outcome_saved = 0;
  for (;;) {
    LatFrame *fr = lat_top_frame();
    LatStrand *cur = current < 0 ? &body : (fr && (uint64_t)current < fr->ntasks ? fr->tasks[(uint64_t)current] : NULL);
    int must_offer = cur && cur->pend_kind == LAT_PEND_YIELDBREAK;
    if (must_offer || cur == NULL || !lat_strand_runnable(cur, fr)) {
      int64_t next = lat_next_runnable(&body, current);
      if (next != -2) {
        current = next;
      } else {
        uint64_t wake;
        if (lat_earliest_sleep(&body, &wake)) {
          if (wake > lat_vnow_ns) lat_vnow_ns = wake;
          int64_t n2 = lat_next_runnable(&body, current);
          if (n2 == -2) {
            fprintf(stderr, "lat: poll scheduler: sleep wake raced (D-104)\n");
            abort();
          }
          current = n2;
        } else if (body_outcome_saved) {
          return;
        } else {
          lat_deadlock_abort(&body);
          return; /* unreachable: abort does not return */
        }
      }
    }
    segments += 1;
    if (segments > 10000000) {
      fprintf(stderr, "lat: poll budget exhausted: segmented strands did not reach Ret (D-104)\n");
      abort();
    }
    LatFrame *fr2 = lat_top_frame();
    LatStrand *s = current < 0 ? &body : (fr2 && (uint64_t)current < fr2->ntasks ? fr2->tasks[(uint64_t)current] : NULL);
    if (s == NULL) continue; /* frame popped under us: re-evaluate at the top */
    int finished = lat_tick_strand(s);
    if (finished) {
      if (current < 0) {
        if (lat_nursery_has_unfinished()) {
          body_outcome_saved = 1;
          current = 0;
        } else {
          return;
        }
      } else {
        if (body_outcome_saved && !lat_nursery_has_unfinished()) return;
        current = -1;
      }
    }
  }
}
"#;

static RUNTIME_SOURCE_ID: AtomicU64 = AtomicU64::new(0);

/// The hosted runtime, as a temporary C source that deletes itself when dropped.
///
/// Executables and shared libraries link it automatically; a static archive does
/// not, because its C caller owns the runtime ABI. A tool that links an archive
/// itself therefore has to hold this for as long as it needs the file.
pub struct HostedRuntime {
    path: PathBuf,
}

impl HostedRuntime {
    /// The source path to pass to the C compiler.
    pub fn path(&self) -> &std::path::Path {
        &self.path
    }
}

// No `Drop`: the file is keyed by the digest of its own content, so deleting it
// would only make the next build pay for the compiler's cache miss again (see
// `write_hosted_runtime`). It is one small file in the temporary directory, and
// the operating system reclaims that directory on its own schedule.

/// Whether the module calls into the hosted runtime.
///
/// The allocator declarations were the only ones that mattered while `String`
/// was a borrowed view; the owned-string runtime (§12.2) allocates and frees
/// byte blocks of its own, so a module that only appends (and never asks for a
/// `&str` length) still needs the same translation unit linked in.
fn needs_hosted_runtime(ir: &str) -> bool {
    const DECLARATIONS: [&str; 3] = [
        "declare ptr @lat_alloc(i64)",
        "declare void @lat_free(ptr)",
        "declare i64 @lat_alloc_len(ptr)",
    ];
    // The owned-string and owned-vector runtimes of §12.2 are self-contained
    // but live in the same translation unit as the allocator they use.
    const RUNTIME_FAMILIES: [&str; 7] = [
        "@lat_str_",
        "@lat_vec_",
        "@lat_io_write",
        // The D-104 segmented-strand runtime (channels, nursery scheduler):
        // same rule — referenced in a declaration, linked from the same TU.
        "@lat_chan_",
        "@lat_nursery_",
        "@lat_run_poll",
        "@lat_sleep_ns",
    ];
    ir.lines().any(|line| {
        DECLARATIONS.contains(&line)
            || line.starts_with("declare ")
                && RUNTIME_FAMILIES.iter().any(|family| line.contains(family))
    })
}

/// The hosted runtime this program needs, when it needs one.
///
/// `build` links it into executables and shared libraries. A static archive is
/// deliberately left alone — its C caller owns the runtime ABI — so whoever links
/// that archive (a test driver, a host program) has to link the same support, and
/// this is how it asks for it.
pub fn hosted_runtime_for(ir: &str) -> Result<Option<HostedRuntime>, Diagnostic> {
    if !needs_hosted_runtime(ir) {
        return Ok(None);
    }
    write_hosted_runtime().map(Some)
}

/// Write the hosted runtime to a **content-addressed** file and keep it there.
///
/// The name used to be unique per build (`<pid>-<instance>`), which looks like
/// good hygiene and is in fact expensive: a C compiler keys its cache by the
/// *path* of its inputs, so every build re-compiled this file from scratch.
/// Measured on `hello.lat`, `clang -O2 hello.ll <runtime> -o out`: **211-216 ms**
/// with a fresh path against **45 ms** with a stable one, on a `lat build
/// --target llvm` total of 244 ms — that is, ~170 ms of every build was a
/// self-inflicted cache miss. Naming the file after the digest of its own source
/// fixes it without introducing staleness: different source, different name, so a
/// hit is always a hit. The file is deliberately left in place (it is a cache
/// entry, not a temporary); a build that finds it reuses it.
fn write_hosted_runtime() -> Result<HostedRuntime, Diagnostic> {
    let digest = lattice_ast::hash::hash_str(HOSTED_RUNTIME_C);
    let path = std::env::temp_dir().join(format!("lattice-hosted-runtime-{}.c", &digest.hex[..16]));
    // The name carries the guarantee; the length is a cheap second check that
    // the file was not truncated by an interrupted writer.
    let complete = std::fs::metadata(&path)
        .map(|meta| meta.len() == HOSTED_RUNTIME_C.len() as u64)
        .unwrap_or(false);
    if complete {
        return Ok(HostedRuntime { path });
    }
    // Write through a unique staging name and rename: the cache entry appears
    // atomically, so a concurrent build never sees a half-written source, and a
    // build that loses the race simply uses the winner's file.
    let id = RUNTIME_SOURCE_ID.fetch_add(1, Ordering::Relaxed);
    let staging = std::env::temp_dir().join(format!(
        "lattice-hosted-runtime-{}-{id}.part",
        std::process::id()
    ));
    let written =
        std::fs::write(&staging, HOSTED_RUNTIME_C.as_bytes()).and_then(|()| match std::fs::rename(
            &staging, &path,
        ) {
            Ok(()) => Ok(()),
            Err(error) if path.exists() => {
                let _ = error;
                Ok(())
            }
            Err(error) => Err(error),
        });
    if let Err(error) = written {
        let _ = std::fs::remove_file(&staging);
        return Err(backend_error(format!(
            "cannot write hosted runtime `{}`: {error}",
            path.display()
        )));
    }
    Ok(HostedRuntime { path })
}

impl Artifacts {
    /// The C11 header for `#[export]` functions (§11.2).
    pub fn header(program: &LirProgram) -> String {
        program.exports.header()
    }
}

/// Build a program.
pub fn build(
    program: &LirProgram,
    opts: &EmitOptions,
    target: BuildTarget,
    toolchain: &Toolchain,
    out: &str,
) -> Result<Artifacts, Diagnostic> {
    let mut emission_opts = opts.clone();
    if target == BuildTarget::FreestandingObj {
        // A freestanding object is linked by its platform runtime, not by a C
        // process entry shim.
        emission_opts.emit_main = false;
    }
    let ir = emit_module(program, &emission_opts)?;
    if lattice_ast::debug::dump("IR") {
        eprintln!("{}", ir);
    }
    if let Err(errs) = verify_ir(&ir) {
        return Err(backend_error(format!(
            "emitted IR failed structural verification: {} (line {})",
            errs[0].message, errs[0].line
        ))
        .with_subcode("IR_INVALID"));
    }
    if !target.needs_toolchain() {
        std::fs::write(out, &ir)
            .map_err(|e| backend_error(format!("cannot write `{out}`: {e}")))?;
        return Ok(Artifacts {
            ir,
            output: Some(out.to_string()),
            opt_verified: false,
        });
    }

    let clang = toolchain.require(ToolKind::Clang)?;
    let ll_path = format!("{out}.ll");
    std::fs::write(&ll_path, &ir)
        .map_err(|e| backend_error(format!("cannot write `{ll_path}`: {e}")))?;

    let hosted_runtime = if needs_hosted_runtime(&ir) {
        match target {
            BuildTarget::Exe | BuildTarget::SharedLib => Some(write_hosted_runtime()?),
            // A static archive deliberately retains the external allocation ABI;
            // its C caller supplies the hosted or platform runtime. Allocation is
            // forbidden in a freestanding object (§11.2), rather than being hidden
            // as an unresolved symbol.
            BuildTarget::FreestandingObj => {
                return Err(
                    backend_error("allocation is forbidden under --freestanding (§11.2)")
                        .with_subcode("FREESTANDING_ALLOC"),
                );
            }
            BuildTarget::StaticLib | BuildTarget::LlvmIr => None,
        }
    } else {
        None
    };

    // `opt -passes=verify` first, when `opt` exists: it is the authoritative check.
    let mut opt_verified = false;
    if let Ok(opt) = toolchain.require(ToolKind::Opt) {
        let status = Command::new(opt)
            .arg("-passes=verify")
            .arg("-disable-output")
            .arg(&ll_path)
            .output()
            .map_err(|e| backend_error(format!("cannot run opt: {e}")))?;
        if !status.status.success() {
            return Err(backend_error(format!(
                "opt -passes=verify rejected the module: {}",
                String::from_utf8_lossy(&status.stderr).trim()
            ))
            .with_subcode("IR_INVALID"));
        }
        opt_verified = true;
    }

    let ar = if target == BuildTarget::StaticLib {
        Some(toolchain.require(ToolKind::Ar)?)
    } else {
        None
    };
    let object_path = format!("{out}.o");
    let mut cmd = Command::new(clang);
    // Optimise what we emit. Without a flag clang compiles at `-O0`, so every
    // native artefact this backend produced was unoptimised code: the measured
    // price was 1.6-2.9x on `arith`, `structure` and `vec` (`docs/perf/BENCH.md` §3,
    // item 4), which is the difference between "native is the fast path" and
    // "native is a different slow path". The reason `-O` was absent was never a
    // decision, and the one defect that lived here - D-91, an `alloca` inside a
    // loop that only `-O0` made fatal - was an IR defect fixed in `emit.rs`
    // (aggregate slots now live in the entry block), not a reason to keep the
    // optimiser off. `-O2` is what the `native -O2` column in `BENCH.md` has
    // been measuring all along.
    cmd.arg(OPT_LEVEL);
    match target {
        BuildTarget::Exe => {
            cmd.arg(&ll_path);
            if let Some(runtime) = &hosted_runtime {
                cmd.arg(&runtime.path);
            }
            cmd.arg("-o").arg(out);
        }
        BuildTarget::FreestandingObj => {
            if let Some(triple) = opts.triple.as_ref() {
                cmd.arg(format!("--target={triple}"));
            }
            cmd.arg("-ffreestanding")
                .arg("-c")
                .arg(&ll_path)
                .arg("-o")
                .arg(out);
        }
        BuildTarget::StaticLib => {
            cmd.arg("-c").arg(&ll_path).arg("-o").arg(&object_path);
        }
        BuildTarget::SharedLib => {
            cmd.arg("-shared").arg(&ll_path);
            if let Some(runtime) = &hosted_runtime {
                cmd.arg(&runtime.path);
            }
            cmd.arg("-o").arg(out);
        }
        BuildTarget::LlvmIr => {}
    }
    let out_res = cmd
        .output()
        .map_err(|e| backend_error(format!("cannot run clang: {e}")))?;
    if !out_res.status.success() {
        return Err(backend_error(format!(
            "clang failed: {}",
            String::from_utf8_lossy(&out_res.stderr).trim()
        ))
        .with_subcode("CLANG"));
    }
    if let Some(ar) = ar {
        // `ar rcs` replaces named members but does not remove stale members
        // from an older archive. Start from a fresh output file.
        let _ = std::fs::remove_file(out);
        let archived = Command::new(ar)
            .arg("rcs")
            .arg(out)
            .arg(&object_path)
            .output()
            .map_err(|e| backend_error(format!("cannot run ar: {e}")))?;
        if !archived.status.success() {
            return Err(backend_error(format!(
                "ar failed: {}",
                String::from_utf8_lossy(&archived.stderr).trim()
            ))
            .with_subcode("AR"));
        }
        let _ = std::fs::remove_file(&object_path);
    }
    Ok(Artifacts {
        ir,
        output: Some(out.to_string()),
        opt_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::Hash;
    use lattice_lir::lir::{LirFn, LirRegion, LirTerm, LirTy};

    fn program() -> LirProgram {
        LirProgram {
            functions: vec![LirFn {
                name: "answer".into(),
                core_hash: Hash::zero(),
                hash: Hash::zero(),
                params: Vec::new(),
                rets: vec![LirTy::int(64, true)],
                entry: 0,
                regions: vec![LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs: vec![lattice_lir::lir::LirInstr::Const(
                        lattice_ast::core::LitVal::Int(42),
                        LirTy::int(64, true),
                    )],
                    results: vec![Some(1)],
                    term: LirTerm::Ret(vec![1], Vec::new()),
                }],
                is_poll: false,
                state_slots: Vec::new(),
                calls: Vec::new(),
            }],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    fn empty_toolchain() -> Toolchain {
        Toolchain {
            clang: None,
            opt: None,
            llc: None,
        }
    }

    #[test]
    fn llvm_ir_needs_no_toolchain() {
        let dir = std::env::temp_dir().join("lat_llvm_test_ir");
        std::fs::create_dir_all(&dir).expect("temp dir");
        let out = dir.join("answer.ll");
        let _ = std::fs::remove_file(&out);
        let a = build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::LlvmIr,
            &empty_toolchain(),
            out.to_str().expect("path"),
        )
        .expect("ir only");
        assert!(!a.opt_verified);
        assert!(a.ir.contains("@lat_answer"));
        let _ = std::fs::remove_file(&out);
    }

    #[test]
    fn native_builds_without_a_toolchain_are_e5005() {
        let dir = std::env::temp_dir().join("lat_llvm_test_exe");
        std::fs::create_dir_all(&dir).expect("temp dir");
        let out = dir.join("answer");
        let d = build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::Exe,
            &empty_toolchain(),
            out.to_str().expect("path"),
        )
        .expect_err("no clang");
        assert_eq!(d.code, ErrorCode::Backend);
        assert_eq!(d.code.code(), "E5005");
        assert!(build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::Exe,
            &empty_toolchain(),
            out.to_str().unwrap()
        )
        .is_err());
        let _ = std::fs::remove_file(format!("{}.ll", out.display()));
    }

    #[test]
    fn emitted_ir_passes_local_verification() {
        let ir = emit_module(&program(), &EmitOptions::default()).expect("emission");
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn headers_are_generated_from_the_export_table() {
        let mut p = program();
        p.exports
            .add_trampoline("sqlite3_step", 64, LirTy::int(32, true));
        let header = Artifacts::header(&p);
        assert!(header.contains("lat_sqlite3_step_safe"));
    }
}

#[cfg(all(test, unix))]
mod hosted_runtime_tests {
    use super::*;
    use lattice_ast::core::LitVal;
    use lattice_ast::Hash;
    use lattice_lir::exports::ExportEntry;
    use lattice_lir::lir::{LirFn, LirInstr, LirRegion, LirTerm, LirTy};

    fn allocation_program() -> LirProgram {
        let element = LirTy::int(64, false);
        let pointer = LirTy::Ptr {
            to: Box::new(element.clone()),
            mutable: true,
        };
        let instructions = vec![
            LirInstr::Alloc {
                ty: element.clone(),
                count: 2,
            },
            LirInstr::Const(LitVal::Int(63), LirTy::u64()),
            LirInstr::Cast {
                from: pointer,
                to: LirTy::u64(),
                value: 0,
            },
            LirInstr::Bin {
                op: "bit:And".into(),
                lhs: 2,
                rhs: 1,
                ty: LirTy::u64(),
            },
            LirInstr::Len(0),
            LirInstr::Const(LitVal::Int(0), LirTy::u64()),
            LirInstr::Load {
                ptr: 0,
                index: 5,
                ty: element.clone(),
            },
            LirInstr::Bin {
                op: "add".into(),
                lhs: 3,
                rhs: 4,
                ty: LirTy::u64(),
            },
            LirInstr::Bin {
                op: "add".into(),
                lhs: 7,
                rhs: 6,
                ty: LirTy::u64(),
            },
            LirInstr::Const(LitVal::Int(42), LirTy::u64()),
            LirInstr::Store {
                ptr: 0,
                index: 5,
                value: 9,
                ty: element.clone(),
            },
            LirInstr::Load {
                ptr: 0,
                index: 5,
                ty: element,
            },
            LirInstr::Bin {
                op: "add".into(),
                lhs: 8,
                rhs: 11,
                ty: LirTy::u64(),
            },
            LirInstr::Free(0),
        ];
        let results = vec![
            Some(0),
            Some(1),
            Some(2),
            Some(3),
            Some(4),
            Some(5),
            Some(6),
            Some(7),
            Some(8),
            Some(9),
            None,
            Some(11),
            Some(12),
            None,
        ];
        let mut exports = lattice_lir::exports::ExportTable::default();
        exports.entries.push(ExportEntry {
            name: "main".into(),
            symbol: "lat_test_alloc".into(),
            params: Vec::new(),
            rets: vec![LirTy::u64()],
            hash: Hash::zero().hex,
        });
        LirProgram {
            functions: vec![LirFn {
                name: "main".into(),
                core_hash: Hash::zero(),
                hash: Hash::zero(),
                params: Vec::new(),
                rets: vec![LirTy::u64()],
                entry: 0,
                regions: vec![LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs: instructions,
                    results,
                    term: LirTerm::Ret(vec![12], Vec::new()),
                }],
                is_poll: false,
                state_slots: Vec::new(),
                calls: Vec::new(),
            }],
            exports,
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    fn run(command: &mut Command) -> std::process::Output {
        command.output().expect("run native test command")
    }

    #[test]
    fn hosted_exe_and_shared_library_provide_the_allocation_abi() {
        let toolchain = Toolchain::detect();
        if toolchain.clang.is_none() {
            return;
        }
        let dir = std::env::temp_dir().join(format!("lat-hosted-runtime-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let program = allocation_program();
        let exe = dir.join("alloc-test");
        build(
            &program,
            &EmitOptions {
                emit_main: true,
                ..EmitOptions::default()
            },
            BuildTarget::Exe,
            &toolchain,
            exe.to_str().unwrap(),
        )
        .expect("hosted executable");
        let output = run(&mut Command::new(&exe));
        assert_eq!(output.status.code(), Some(58), "{output:?}");

        let shared = dir.join("liballoc-test.so");
        build(
            &program,
            &EmitOptions::default(),
            BuildTarget::SharedLib,
            &toolchain,
            shared.to_str().unwrap(),
        )
        .expect("hosted shared library");
        let caller = dir.join("caller.c");
        std::fs::write(
            &caller,
            "#include <stdint.h>\nuint64_t lat_test_alloc(void);\nint main(void) { return lat_test_alloc() == 58 ? 0 : 1; }\n",
        )
        .unwrap();
        let caller_exe = dir.join("shared-caller");
        let rpath = format!("-Wl,-rpath,{}", dir.display());
        let linked = run(Command::new(toolchain.clang.as_ref().unwrap()).args([
            caller.to_str().unwrap(),
            shared.to_str().unwrap(),
            rpath.as_str(),
            "-o",
            caller_exe.to_str().unwrap(),
        ]));
        assert!(linked.status.success(), "{linked:?}");
        let output = run(&mut Command::new(&caller_exe));
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn freestanding_object_rejects_hosted_allocation() {
        let toolchain = Toolchain::detect();
        if toolchain.clang.is_none() {
            return;
        }
        let dir =
            std::env::temp_dir().join(format!("lat-freestanding-alloc-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let object = dir.join("alloc-test.o");
        let error = build(
            &allocation_program(),
            &EmitOptions::default(),
            BuildTarget::FreestandingObj,
            &toolchain,
            object.to_str().unwrap(),
        )
        .expect_err("freestanding allocation must be rejected");
        assert_eq!(error.code, ErrorCode::Backend);
        assert_eq!(error.subcode, Some("FREESTANDING_ALLOC"));
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn freestanding_object_has_no_hosted_main_shim() {
        let toolchain = Toolchain::detect();
        if toolchain.clang.is_none() {
            return;
        }
        let dir =
            std::env::temp_dir().join(format!("lat-freestanding-object-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let object = dir.join("scalar-test.o");
        let mut program = allocation_program();
        program.functions[0].regions[0].instrs =
            vec![LirInstr::Const(LitVal::Int(42), LirTy::u64())];
        program.functions[0].regions[0].results = vec![Some(0)];
        program.functions[0].regions[0].term = LirTerm::Ret(vec![0], Vec::new());
        build(
            &program,
            &EmitOptions {
                emit_main: true,
                ..EmitOptions::default()
            },
            BuildTarget::FreestandingObj,
            &toolchain,
            object.to_str().unwrap(),
        )
        .expect("freestanding scalar object");
        let symbols = match Command::new("nm").arg("-g").arg(&object).output() {
            Ok(output) => output,
            Err(_) => return,
        };
        assert!(symbols.status.success(), "{symbols:?}");
        let symbols = String::from_utf8_lossy(&symbols.stdout);
        assert!(
            !symbols.lines().any(|line| line.ends_with(" T main")),
            "hosted main shim leaked into freestanding object: {symbols}"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn static_archive_leaves_allocation_to_its_caller() {
        let toolchain = Toolchain::detect();
        if toolchain.clang.is_none() || !toolchain.has(ToolKind::Ar) {
            return;
        }
        let dir = std::env::temp_dir().join(format!("lat-static-runtime-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let archive = dir.join("liballoc-test.a");
        build(
            &allocation_program(),
            &EmitOptions::default(),
            BuildTarget::StaticLib,
            &toolchain,
            archive.to_str().unwrap(),
        )
        .expect("static archive");
        let caller = dir.join("caller.c");
        std::fs::write(
            &caller,
            format!(
                "{HOSTED_RUNTIME_C}\nuint64_t lat_test_alloc(void);\nint main(void) {{ return lat_test_alloc() == 58 ? 0 : 1; }}\n"
            ),
        )
        .unwrap();
        let caller_exe = dir.join("static-caller");
        let linked = run(Command::new(toolchain.clang.as_ref().unwrap()).args([
            caller.to_str().unwrap(),
            archive.to_str().unwrap(),
            "-o",
            caller_exe.to_str().unwrap(),
        ]));
        assert!(linked.status.success(), "{linked:?}");
        let output = run(&mut Command::new(&caller_exe));
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let _ = std::fs::remove_dir_all(dir);
    }
}

#[cfg(test)]
mod static_archive_tests {
    use super::*;
    use crate::toolchain::Toolchain;
    use lattice_ast::core::LitVal;
    use lattice_ast::Hash;
    use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy};
    use std::process::Command;

    fn program() -> LirProgram {
        let ty = LirTy::int(64, true);
        LirProgram {
            functions: vec![LirFn {
                name: "answer".into(),
                core_hash: Hash::zero(),
                hash: Hash::zero(),
                params: vec![],
                rets: vec![ty.clone()],
                entry: 0,
                regions: vec![LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: vec![],
                    instrs: vec![LirInstr::Const(LitVal::Int(42), ty)],
                    results: vec![Some(0)],
                    term: LirTerm::Ret(vec![0], Vec::new()),
                }],
                is_poll: false,
                state_slots: vec![],
                calls: vec![],
            }],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    #[test]
    fn static_library_is_a_real_ar_archive_when_tools_exist() {
        let toolchain = Toolchain::detect();
        if toolchain.clang.is_none() || !toolchain.has(ToolKind::Ar) {
            return;
        }
        let dir = std::env::temp_dir().join(format!("lat-archive-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let archive = dir.join("libanswer.a");
        let artifacts = build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::StaticLib,
            &toolchain,
            archive.to_str().unwrap(),
        )
        .expect("static archive");
        assert_eq!(artifacts.output.as_deref(), Some(archive.to_str().unwrap()));
        assert!(archive.exists());
        let list = Command::new("ar")
            .arg("t")
            .arg(&archive)
            .output()
            .expect("ar");
        assert!(
            list.status.success(),
            "ar rejected the artifact: {}",
            String::from_utf8_lossy(&list.stderr)
        );
        assert!(!list.stdout.is_empty(), "archive contains no object");
        let _ = std::fs::remove_dir_all(dir);
    }
}
