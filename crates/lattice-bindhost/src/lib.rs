//! The dlopen-backed bind host (SPEC §7.2, DEVIATIONS D-105).
//!
//! `lattice-vm` owns the bind-call contract — argument/return conversion by
//! erased type, trace recording, replay — but stays `#![forbid(unsafe_code)]`
//! and never crosses the C boundary itself. This crate is the crossing: it
//! opens the libraries a program's bind table names, resolves each symbol,
//! and calls it through a trampoline matched to the erased signature.
//!
//! The trampoline normalises every integer/pointer argument to one `u64`
//! register slot (on SysV AMD64 a callee reads only the lanes its prototype
//! names, so an `i32` parameter reads the low half of the slot an `i64`
//! would fill) and supports up to six such arguments with a scalar or `void`
//! result. Floating-point shapes get their own small set of forms. Anything
//! else is refused with the shape named, never guessed at.
//!
//! This crate is part of the host TCB for `lat run` only: hand it a program
//! whose bind table you trust (the CLI does, after the bundle/pipeline
//! checks), because a bind call is a call into arbitrary native code by
//! construction.

#![deny(unsafe_op_in_unsafe_fn)]

use lattice_lir::lir::{BindFn, LirTy};
use lattice_vm::bind::{BindArg, BindHost, BindRet};
use std::collections::BTreeMap;
use std::ffi::{c_char, c_int, c_void, CString};

mod sys {
    use std::ffi::{c_char, c_int, c_void};
    extern "C" {
        pub fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
        pub fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        pub fn dlerror() -> *mut c_char;
    }
    /// `RTLD_NOW`: resolve every symbol at open, so a missing one is an
    /// open-time error rather than a mid-run surprise.
    pub const RTLD_NOW: c_int = 2;
}

fn dlerror_text() -> String {
    // SAFETY: dlerror returns a NUL-terminated diagnostic owned by the
    // dynamic linker; reading it as a CStr until the next dl* call is the
    // documented contract.
    unsafe {
        let p = sys::dlerror();
        if p.is_null() {
            return "unknown dynamic-linker error".into();
        }
        let mut len = 0usize;
        while *p.add(len) != 0 {
            len += 1;
        }
        String::from_utf8_lossy(std::slice::from_raw_parts(p.cast::<u8>(), len)).into_owned()
    }
}

/// The libraries `lib = "c"` might spell on this platform, most specific
/// first. A `lib` that already looks like a file name (contains `.` or `/`)
/// is tried as written first.
fn lib_candidates(lib: &str) -> Vec<String> {
    let mut v = Vec::new();
    if lib.contains('.') || lib.contains('/') {
        v.push(lib.to_string());
    }
    v.push(format!("lib{lib}.so.6"));
    v.push(format!("lib{lib}.so"));
    v.push(format!("lib{lib}.dylib"));
    v.push(lib.to_string());
    v
}

/// Open one library by candidate name; the error names the whole search.
fn open_library(lib: &str) -> Result<*mut c_void, String> {
    let candidates = lib_candidates(lib);
    let mut last = String::new();
    for cand in &candidates {
        let Ok(name) = CString::new(cand.as_str()) else {
            continue;
        };
        // SAFETY: `name` is a NUL-terminated C string valid for the call.
        let handle = unsafe { sys::dlopen(name.as_ptr(), sys::RTLD_NOW) };
        if !handle.is_null() {
            return Ok(handle);
        }
        last = dlerror_text();
    }
    Err(format!(
        "cannot open library for bind lib `{lib}` (tried {}): {last}",
        candidates.join(", ")
    ))
}

/// The dlopen-backed host. Library handles stay open for the host's life;
/// symbols are resolved lazily and cached per (lib, symbol).
pub struct DlopenBindHost {
    libs: BTreeMap<String, *mut c_void>,
    symbols: BTreeMap<(String, String), *mut c_void>,
}

// The handles are only ever passed back to dlopen/dlsym, which are
// thread-safe; the raw pointers never leave this crate.
unsafe impl Send for DlopenBindHost {}
unsafe impl Sync for DlopenBindHost {}

impl DlopenBindHost {
    /// Open every library the bind table names. Fails on the first library
    /// that cannot be opened — a run that would trap mid-program on a bind
    /// it cannot load is refused before it starts instead.
    pub fn open(binds: &BTreeMap<String, BindFn>) -> Result<DlopenBindHost, String> {
        let mut host = DlopenBindHost {
            libs: BTreeMap::new(),
            symbols: BTreeMap::new(),
        };
        let mut names: Vec<&str> = binds.values().map(|b| b.lib.as_str()).collect();
        names.sort();
        names.dedup();
        for lib in names {
            host.libs.insert(lib.to_string(), open_library(lib)?);
        }
        Ok(host)
    }

    fn resolve(&mut self, bind: &BindFn) -> Result<*mut c_void, String> {
        let key = (bind.lib.clone(), bind.symbol.clone());
        if let Some(p) = self.symbols.get(&key) {
            return Ok(*p);
        }
        let Some(handle) = self.libs.get(&bind.lib).copied() else {
            return Err(format!("library `{}` was not opened", bind.lib));
        };
        let name = CString::new(bind.symbol.as_str())
            .map_err(|_| format!("bind symbol `{}` contains a NUL byte", bind.symbol))?;
        // SAFETY: `handle` comes from a successful dlopen above and `name`
        // is NUL-terminated for the call.
        let p = unsafe { sys::dlsym(handle, name.as_ptr()) };
        if p.is_null() {
            return Err(format!(
                "lib{} does not export `{}`: {}",
                bind.lib,
                bind.symbol,
                dlerror_text()
            ));
        }
        self.symbols.insert(key, p);
        Ok(p)
    }
}

type I6 = unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> u64;
type V6 = unsafe extern "C" fn(u64, u64, u64, u64, u64, u64);

fn is_float(ty: &LirTy) -> bool {
    matches!(ty, LirTy::Float { .. })
}

/// Call one resolved symbol through the trampoline its erased signature
/// selects. `storage` keeps every `Bytes` argument alive across the call.
fn trampoline(
    sym: *mut c_void,
    bind: &BindFn,
    args: &[BindArg],
    storage: &[Vec<u8>],
) -> Result<Vec<BindRet>, String> {
    let unsupported = |what: &str| -> String {
        format!(
            "bind `{}` ({}) {what}: params {:?}, rets {:?}",
            bind.name, bind.symbol, bind.params, bind.rets
        )
    };
    let any_float = bind.params.iter().any(is_float) || bind.rets.iter().any(is_float);
    if any_float {
        return match trampoline_float(sym, bind, args, storage) {
            Some(r) => r,
            None => Err(unsupported("floating bind shape is not supported")),
        };
    }
    if args.len() > 6 {
        return Err(unsupported("has more than six integer arguments"));
    }
    if bind.rets.len() > 1 {
        return Err(unsupported("has more than one result"));
    }
    // Normalise: every argument becomes one register slot. `Bytes` slots
    // point at their storage buffers, in the order the arguments appear;
    // pointers lend their arena address for the call.
    let mut storage_iter = storage.iter();
    let mut final_slots: Vec<u64> = Vec::with_capacity(args.len());
    for arg in args {
        final_slots.push(match arg {
            BindArg::Bytes(_) => {
                let buf = storage_iter.next().expect("storage per Bytes argument");
                buf.as_ptr() as u64
            }
            BindArg::Int(i) => *i as u64,
            BindArg::UInt(u) => *u,
            BindArg::Bool(b) => u64::from(*b),
            BindArg::Ptr(p) => *p as u64,
            BindArg::Float(_) => 0,
        });
    }
    while final_slots.len() < 6 {
        final_slots.push(0);
    }
    let a = final_slots;
    // SAFETY: `sym` is a resolved C function whose erased signature the bind
    // table declares; the trampoline passes six register slots, of which the
    // callee reads the ones its prototype names (SysV AMD64 argument
    // registers). This is the documented C1 crossing shape (see the crate
    // docs): integer/pointer arguments only, at most six, scalar result.
    unsafe {
        if bind.rets.is_empty() {
            let f: V6 = std::mem::transmute(sym);
            f(a[0], a[1], a[2], a[3], a[4], a[5]);
            return Ok(vec![BindRet::Unit]);
        }
        let f: I6 = std::mem::transmute(sym);
        let r = f(a[0], a[1], a[2], a[3], a[4], a[5]);
        // The register holds the result at the declared width, but the
        // upper bits are the callee's business: a C `int` return of -1
        // arrives as `0xFFFF_FFFF` in RAX, zero-extended by the write to
        // EAX. A signed result narrower than 64 bits must be
        // sign-extended from its width and an unsigned one masked to it,
        // or a refused `open` reads back as a huge positive descriptor
        // (found by `std::fs::exists` on a missing path, D-119 step 0).
        let ret = match &bind.rets[0] {
            LirTy::Int { signed: true, bits } => {
                let shift = 64u32 - u32::from((*bits).min(64));
                BindRet::Int(((r << shift) as i64) >> shift)
            }
            LirTy::Bool => BindRet::Int(r as i64),
            LirTy::Int { bits, .. } => {
                let shift = 64u32 - u32::from((*bits).min(64));
                BindRet::UInt(if shift == 0 { r } else { (r << shift) >> shift })
            }
            _ => return Err(unsupported("has a non-scalar result")),
        };
        Ok(vec![ret])
    }
}

/// The floating forms: only the shapes a bind can spell today — one or two
/// `f64` arguments with an `f64` result, and `f64` argument(s) with an
/// integer result do not mix registers, so they are refused rather than
/// approximated.
fn trampoline_float(
    sym: *mut c_void,
    bind: &BindFn,
    args: &[BindArg],
    _storage: &[Vec<u8>],
) -> Option<Result<Vec<BindRet>, String>> {
    let floats: Vec<f64> = args
        .iter()
        .map(|a| match a {
            BindArg::Float(f) => Some(*f),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let want_ret = bind.rets.len() == 1 && is_float(&bind.rets[0]);
    if !want_ret || bind.params.iter().any(|t| !is_float(t)) {
        return None;
    }
    // SAFETY: same contract as the integer trampoline; the erased signature
    // is all-`f64` (at most two arguments, which the first two XMM registers
    // carry), and the result is `f64`.
    unsafe {
        let r = match floats.len() {
            0 => {
                let f: unsafe extern "C" fn() -> f64 = std::mem::transmute(sym);
                f()
            }
            1 => {
                let f: unsafe extern "C" fn(f64) -> f64 = std::mem::transmute(sym);
                f(floats[0])
            }
            2 => {
                let f: unsafe extern "C" fn(f64, f64) -> f64 = std::mem::transmute(sym);
                f(floats[0], floats[1])
            }
            _ => return None,
        };
        Some(Ok(vec![BindRet::Float(r)]))
    }
}

impl BindHost for DlopenBindHost {
    fn call(&mut self, bind: &BindFn, args: &[BindArg]) -> Result<Vec<BindRet>, String> {
        if args.len() != bind.params.len() {
            return Err(format!(
                "bind `{}` called with {} argument(s) for {} declared",
                bind.name,
                args.len(),
                bind.params.len()
            ));
        }
        // Materialise `Bytes` storage once, in argument order, and keep it
        // alive until the trampoline returns.
        let storage: Vec<Vec<u8>> = args
            .iter()
            .filter_map(|a| match a {
                BindArg::Bytes(b) => Some(b.clone()),
                _ => None,
            })
            .collect();
        let sym = self.resolve(bind)?;
        trampoline(sym, bind, args, &storage)
    }
}

// `c_char`/`c_int` are re-exported through `sys`; referenced here so the
// public surface does not warn about unused imports on some cfg spellings.
#[allow(dead_code)]
fn _types(_: *const c_char, _: c_int) {
    let _ = std::mem::size_of::<c_void>();
}

pub mod serve;
