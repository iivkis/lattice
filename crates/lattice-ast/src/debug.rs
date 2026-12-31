//! The compiler's debug switches, in one place.
//!
//! `LAT_DUMP_*` prints an intermediate representation to stderr and
//! `LAT_TRACE_VM` traces execution. They are developer aids, not part of the
//! language, the CLI contract or the JSON surface: nothing machine-reads their
//! output, they are silent unless set, and [`docs/tools/DEBUGGING.md`] lists every
//! one. Each name used to be spelled out at its call site, which left fifteen
//! undocumented environment reads scattered over five crates; asking here
//! makes the set enumerable (DIRECTION §10.1).
//!
//! [`docs/tools/DEBUGGING.md`]: ../../../docs/tools/DEBUGGING.md

/// `LAT_DUMP_<WHAT>` — set and non-empty to dump `what` to stderr.
///
/// The value is ignored: the switch is on or off, so `LAT_DUMP_CORE=0` still
/// dumps. A variable that is set but empty (a common shell accident,
/// `LAT_DUMP_CORE=`) is treated as off.
pub fn dump(what: &str) -> bool {
    set(&format!("LAT_DUMP_{what}"))
}

/// The switches the interpreter reads while it runs, and the reason they are
/// read once.
///
/// A debug switch is **process configuration**, not a property of an
/// instruction. Reading one is `std::env::var_os`: on Unix a lock, a key
/// `CString` and a value `OsString` per call. The VM used to call it on every
/// region entry and every derived call, which measured 26 ns per region entry
/// and 41 % of `fib` (`docs/perf/BENCH.md` §2.8). The environment is fixed when the
/// process starts, so it is read once, here, and every site reads a field.
#[derive(Clone, Copy, Debug)]
pub struct Switches {
    /// `LAT_TRACE_VM`: trace each VM step with its bound parameters.
    pub trace_vm: bool,
    /// `LAT_DUMP_DERIVE_VALUES`: print the values the monomorphiser and the VM
    /// encode.
    pub derive_values: bool,
}

/// The switches, read from the environment on first use and then fixed.
///
/// Nothing in the tree changes the environment after start-up (a caller that
/// needs different switches runs a different process), so caching cannot make a
/// switch disagree with the environment it was read from.
pub fn switches() -> &'static Switches {
    static SWITCHES: std::sync::OnceLock<Switches> = std::sync::OnceLock::new();
    SWITCHES.get_or_init(|| Switches {
        trace_vm: set("LAT_TRACE_VM"),
        derive_values: set("LAT_DUMP_DERIVE_VALUES"),
    })
}

/// `LAT_TRACE_VM` — set and non-empty to trace the VM's steps.
pub fn trace_vm() -> bool {
    switches().trace_vm
}

/// `LAT_DUMP_DERIVE_VALUES` — set and non-empty to print derived values.
pub fn derive_values() -> bool {
    switches().derive_values
}

/// `LAT_STATS` — `Some(1)` counts instructions per opcode family, `Some(2)`
/// also times each family (`docs/tools/DEBUGGING.md`). Unset or empty is `None`.
///
/// Level 2 puts a clock in the interpreter's hot loop, so it measures a slower
/// program than level 1; the report says which level produced the numbers.
pub fn stats() -> Option<u8> {
    let value = std::env::var_os("LAT_STATS")?;
    let text = value.to_string_lossy();
    if text.is_empty() {
        return None;
    }
    Some(if text.trim() == "2" { 2 } else { 1 })
}

fn set(name: &str) -> bool {
    std::env::var_os(name).is_some_and(|v| !v.is_empty())
}
