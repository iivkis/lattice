//! The compiler's debug switches, in one place.
//!
//! `LAT_DUMP_*` prints an intermediate representation to stderr and
//! `LAT_TRACE_VM` traces execution. They are developer aids, not part of the
//! language, the CLI contract or the JSON surface: nothing machine-reads their
//! output, they are silent unless set, and [`docs/DEBUGGING.md`] lists every
//! one. Each name used to be spelled out at its call site, which left fifteen
//! undocumented environment reads scattered over five crates; asking here
//! makes the set enumerable (DIRECTION §10.1).
//!
//! [`docs/DEBUGGING.md`]: ../../../docs/DEBUGGING.md

/// `LAT_DUMP_<WHAT>` — set and non-empty to dump `what` to stderr.
///
/// The value is ignored: the switch is on or off, so `LAT_DUMP_CORE=0` still
/// dumps. A variable that is set but empty (a common shell accident,
/// `LAT_DUMP_CORE=`) is treated as off.
pub fn dump(what: &str) -> bool {
    set(&format!("LAT_DUMP_{what}"))
}

/// `LAT_TRACE_VM` — set and non-empty to trace the VM's steps.
pub fn trace_vm() -> bool {
    set("LAT_TRACE_VM")
}

/// `LAT_STATS` — `Some(1)` counts instructions per opcode family, `Some(2)`
/// also times each family (`docs/DEBUGGING.md`). Unset or empty is `None`.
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
