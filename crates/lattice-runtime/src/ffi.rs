//! VM bind dispatch: `dlopen` + `libffi` (SPEC §7.2 rule 5, §1).
//!
//! This module is the crate's one audited unsafe surface: the audit
//! lists `lattice-runtime` under `UNSAFE_BY_DESIGN` (D-105) and the
//! crate root denies `unsafe_op_in_unsafe_fn`, so every foreign call
//! below is an explicit block around the operation it authorises.
//! AOT never comes here — it declares the symbol and links `-l<lib>`
//! directly (§11.2: no `libffi`/`dlopen` in native artifacts).
//!
//! No `ffi.h` is assumed at build time (absent on this host): the
//! libffi ABI structs and entry points are declared by hand for the
//! 64-bit targets §7.2 supports, and libffi itself is `dlopen`ed at
//! first use. Prepared cifs are cached per (lib, symbol, signature)
//! and leaked for the process lifetime, like the library handles.

use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void, CString};
use std::sync::{Mutex, OnceLock};

/// Scalar shapes a bind argument or return can take. Widths are the
/// C ones (§7.2): `c_int` is 32-bit; the long/size family is 64-bit.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ScalTy {
    Void,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    Ptr,
}

/// One marshalled argument: raw little-endian bits for integers and
/// pointers (sign is the callee's business), a double for floats
/// (narrowed to `f32` when the shape says so).
#[derive(Clone, Copy, Debug)]
pub enum ArgVal {
    Int(u64),
    Float(f64),
}

#[derive(Clone, Copy, Debug)]
pub enum RetVal {
    Void,
    Int(u64),
    Float(f64),
}

#[derive(Clone, Debug)]
pub enum Error {
    /// No candidate name for the logical library could be loaded.
    LoadLibrary(String, String),
    /// The library loaded but does not export the symbol.
    MissingSymbol(String, String),
    /// `ffi_prep_cif` rejected the signature (status code).
    BadPrep(i32),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::LoadLibrary(lib, why) => write!(f, "cannot load library `{lib}`: {why}"),
            Error::MissingSymbol(lib, sym) => write!(f, "library `{lib}` has no symbol `{sym}`"),
            Error::BadPrep(s) => write!(f, "ffi_prep_cif failed with status {s}"),
        }
    }
}
impl std::error::Error for Error {}

#[repr(C)]
struct FfiType {
    size: usize,
    alignment: u16,
    typ: u16,
    elements: *mut FfiType,
}

#[repr(C)]
struct FfiCif {
    abi: u32,
    nargs: u32,
    arg_types: *mut *mut FfiType,
    rtype: *mut FfiType,
    bytes: u32,
    flags: u32,
}

type PrepCif =
    unsafe extern "C" fn(*mut FfiCif, u32, u32, *mut FfiType, *mut *mut FfiType) -> c_int;
type CallFn = unsafe extern "C" fn(*mut FfiCif, *mut c_void, *mut c_void, *mut *mut c_void);

extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlerror() -> *mut c_char;
}

/// `RTLD_NOW | RTLD_GLOBAL`: resolve eagerly, export symbols onward.
const RTLD_NOW_GLOBAL: c_int = 2 | 0x100;

fn last_dl_error() -> String {
    // SAFETY: dlerror returns a static loader-owned string (or null).
    let text = unsafe { dlerror() };
    if text.is_null() {
        return "dlopen failed".into();
    }
    // SAFETY: the loader guarantees a NUL-terminated static string here.
    unsafe { std::ffi::CStr::from_ptr(text) }
        .to_string_lossy()
        .into_owned()
}

struct LibFfi {
    prep_cif: PrepCif,
    call: CallFn,
    types: HashMap<ScalTy, *mut FfiType>,
}
// SAFETY: the pointers are libffi's own process-lifetime objects and
// entry points; `ffi_call` is thread-safe given per-call storage.
unsafe impl Send for LibFfi {}
unsafe impl Sync for LibFfi {}

static LIBFFI: OnceLock<Result<LibFfi, Error>> = OnceLock::new();

fn libffi() -> Result<&'static LibFfi, Error> {
    match LIBFFI.get_or_init(init_libffi) {
        Ok(ffi) => Ok(ffi),
        Err(e) => Err(e.clone()),
    }
}

fn init_libffi() -> Result<LibFfi, Error> {
    let mut handle: *mut c_void = std::ptr::null_mut();
    for name in ["libffi.so.8", "libffi.so", "libffi.so.6", "libffi.so.1"] {
        let cname = CString::new(name).expect("static name");
        // SAFETY: `cname` outlives the call; flags are plain bits.
        handle = unsafe { dlopen(cname.as_ptr(), RTLD_NOW_GLOBAL) };
        if !handle.is_null() {
            break;
        }
    }
    if handle.is_null() {
        return Err(Error::LoadLibrary(
            "ffi".into(),
            format!("libffi itself cannot be loaded ({})", last_dl_error()),
        ));
    }
    let sym = |name: &str| -> Result<*mut c_void, Error> {
        let cname = CString::new(name).expect("static name");
        // SAFETY: name is a valid C string; handle is a live dlopen result.
        let ptr = unsafe { dlsym(handle, cname.as_ptr()) };
        if ptr.is_null() {
            return Err(Error::MissingSymbol("ffi".into(), name.into()));
        }
        Ok(ptr)
    };
    let mut types = HashMap::new();
    for (shape, name) in [
        (ScalTy::Void, "ffi_type_void"),
        (ScalTy::I8, "ffi_type_sint8"),
        (ScalTy::U8, "ffi_type_uint8"),
        (ScalTy::I16, "ffi_type_sint16"),
        (ScalTy::U16, "ffi_type_uint16"),
        (ScalTy::I32, "ffi_type_sint32"),
        (ScalTy::U32, "ffi_type_uint32"),
        (ScalTy::I64, "ffi_type_sint64"),
        (ScalTy::U64, "ffi_type_uint64"),
        (ScalTy::F32, "ffi_type_float"),
        (ScalTy::F64, "ffi_type_double"),
        (ScalTy::Ptr, "ffi_type_pointer"),
    ] {
        // The exported object *is* the `ffi_type`; its address is the
        // `ffi_type*` libffi wants.
        types.insert(shape, sym(name)? as *mut FfiType);
    }
    Ok(LibFfi {
        // SAFETY: dlsym returned the real entry points (checked non-null).
        prep_cif: unsafe { std::mem::transmute::<*mut c_void, PrepCif>(sym("ffi_prep_cif")?) },
        call: unsafe { std::mem::transmute::<*mut c_void, CallFn>(sym("ffi_call")?) },
        types,
    })
}

type SigKey = (String, String, ScalTy, Vec<ScalTy>);

struct Prepared {
    cif: *mut FfiCif,
    target: usize,
}
// SAFETY: see LibFfi — prepared cifs are immutable once published and
// `ffi_call` takes per-call storage.
unsafe impl Send for Prepared {}
unsafe impl Sync for Prepared {}

static PREPARED: OnceLock<Mutex<HashMap<SigKey, Prepared>>> = OnceLock::new();
static HANDLES: OnceLock<Mutex<HashMap<String, usize>>> = OnceLock::new();

fn handle_for(lib: &str) -> Result<usize, Error> {
    let cache = HANDLES.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(handle) = cache.lock().expect("handle cache").get(lib) {
        return Ok(*handle);
    }
    // Logical name (§7.2: toolchain-private OS mapping). Versioned
    // sonames come before the bare dev name, which on Debian is a
    // linker script `dlopen` cannot read.
    let mut last = String::new();
    for cand in [
        format!("lib{lib}.so"),
        format!("lib{lib}.so.6"),
        format!("lib{lib}.so.1"),
        format!("lib{lib}.so.0"),
        lib.to_string(),
    ] {
        let cname = CString::new(cand.as_str()).expect("logical lib name");
        // SAFETY: `cname` outlives the call.
        let handle = unsafe { dlopen(cname.as_ptr(), RTLD_NOW_GLOBAL) };
        if !handle.is_null() {
            cache
                .lock()
                .expect("handle cache")
                .insert(lib.to_string(), handle as usize);
            return Ok(handle as usize);
        }
        last = last_dl_error();
    }
    Err(Error::LoadLibrary(lib.to_string(), last))
}

fn symbol_for(lib: &str, symbol: &str) -> Result<usize, Error> {
    let handle = handle_for(lib)? as *mut c_void;
    let cname = CString::new(symbol).expect("bind symbol name");
    // SAFETY: handle is a live dlopen result. The null-handle retry is
    // RTLD_DEFAULT, which also resolves symbols the host already carries.
    let mut ptr = unsafe { dlsym(handle, cname.as_ptr()) };
    if ptr.is_null() {
        // SAFETY: null handle is RTLD_DEFAULT by definition here.
        ptr = unsafe { dlsym(std::ptr::null_mut(), cname.as_ptr()) };
    }
    if ptr.is_null() {
        return Err(Error::MissingSymbol(lib.to_string(), symbol.to_string()));
    }
    Ok(ptr as usize)
}

fn prepare(
    lib: &str,
    symbol: &str,
    ret: ScalTy,
    args: &[(ScalTy, ArgVal)],
) -> Result<Prepared, Error> {
    let ffi = libffi()?;
    let key: SigKey = (
        lib.to_string(),
        symbol.to_string(),
        ret,
        args.iter().map(|(shape, _)| *shape).collect(),
    );
    let cache = PREPARED.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(hit) = cache.lock().expect("cif cache").get(&key) {
        return Ok(Prepared {
            cif: hit.cif,
            target: hit.target,
        });
    }
    let target = symbol_for(lib, symbol)?;
    let mut atypes: Vec<*mut FfiType> = args.iter().map(|(shape, _)| ffi.types[shape]).collect();
    let atypes_ptr = atypes.as_mut_ptr();
    let cif = Box::into_raw(Box::new(FfiCif {
        abi: 0,
        nargs: args.len() as u32,
        arg_types: atypes_ptr,
        rtype: ffi.types[&ret],
        bytes: 0,
        flags: 0,
    }));
    // FFI_DEFAULT_ABI is 1 on the supported 64-bit targets; trying the
    // neighbours keeps a wrong target reporting BadPrep, not mis-calling.
    let mut status = -1;
    for abi in [1u32, 2, 0] {
        // SAFETY: cif/atypes are freshly allocated and outlive the call;
        // libffi fills cif in place.
        status = unsafe {
            (*cif).abi = abi;
            (ffi.prep_cif)(cif, abi, args.len() as u32, ffi.types[&ret], atypes_ptr)
        };
        if status == 0 {
            break;
        }
    }
    if status != 0 {
        // SAFETY: cif was allocated above and not yet handed out.
        drop(unsafe { Box::from_raw(cif) });
        return Err(Error::BadPrep(status));
    }
    std::mem::forget(atypes);
    cache
        .lock()
        .expect("cif cache")
        .insert(key, Prepared { cif, target });
    Ok(Prepared { cif, target })
}

/// Call `symbol` from logical library `lib` with marshalled arguments.
/// Pointer arguments carry host addresses; buffers they point at must
/// outlive the call (the VM's arena owns them).
pub fn call(
    lib: &str,
    symbol: &str,
    ret: ScalTy,
    args: &[(ScalTy, ArgVal)],
) -> Result<RetVal, Error> {
    let ffi = libffi()?;
    let prep = prepare(lib, symbol, ret, args)?;
    // One 16-byte slot per argument: libffi reads the ffi_type's width
    // from the slot pointer, and 16 bytes covers every shape above.
    #[repr(C, align(16))]
    struct Slot([u8; 16]);
    let mut slots: Vec<Slot> = args
        .iter()
        .map(|(shape, value)| {
            let mut slot = Slot([0u8; 16]);
            match (*shape, *value) {
                (ScalTy::F32, ArgVal::Float(v)) => {
                    slot.0[..4].copy_from_slice(&(v as f32).to_bits().to_le_bytes())
                }
                (ScalTy::F64, ArgVal::Float(v)) => {
                    slot.0[..8].copy_from_slice(&v.to_bits().to_le_bytes())
                }
                (_, ArgVal::Int(bits)) => slot.0[..8].copy_from_slice(&bits.to_le_bytes()),
                _ => {}
            }
            slot
        })
        .collect();
    let mut avalue: Vec<*mut c_void> = slots
        .iter_mut()
        .map(|s| s.0.as_mut_ptr() as *mut c_void)
        .collect();
    let mut retval = Slot([0u8; 16]);
    let rvalue = if ret == ScalTy::Void {
        std::ptr::null_mut()
    } else {
        retval.0.as_mut_ptr() as *mut c_void
    };
    // SAFETY: cif was prepared for exactly this signature; every
    // avalue slot outlives the call; rvalue points at 16 writable
    // bytes (or is null for a void return, as libffi requires).
    // Argument order is (cif, fnptr, rvalue, avalues) — swapping the
    // middle two makes libffi call the return-value buffer (D-105).
    unsafe {
        (ffi.call)(
            prep.cif,
            prep.target as *mut c_void,
            rvalue,
            avalue.as_mut_ptr(),
        )
    }
    let word = |b: &[u8]| u64::from_le_bytes(b[..8].try_into().expect("8 bytes"));
    Ok(match ret {
        ScalTy::Void => RetVal::Void,
        ScalTy::F32 => RetVal::Float(f32::from_bits(u32::from_le_bytes(
            retval.0[..4].try_into().expect("4"),
        )) as f64),
        ScalTy::F64 => RetVal::Float(f64::from_bits(word(&retval.0))),
        _ => RetVal::Int(word(&retval.0)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn calls_labs() {
        let r = call(
            "c",
            "labs",
            ScalTy::I64,
            &[(ScalTy::I64, ArgVal::Int((-41i64) as u64))],
        )
        .unwrap();
        assert!(matches!(r, RetVal::Int(b) if b == 41), "{r:?}");
    }
}
