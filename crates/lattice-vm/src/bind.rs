//! Bind-call execution (SPEC §7.2, DEVIATIONS D-105).
//!
//! A call whose target names a [`BindFn`] in the program's bind table crosses
//! the C boundary. The VM owns the argument/return conversion and the trace
//! recording; the crossing itself belongs to a [`BindHost`] implementation —
//! the reference toolchain attaches a dlopen-backed host
//! (`lattice-bindhost`), never linked into this crate, which stays
//! `#![forbid(unsafe_code)]`. When no host is attached, a bind call is an
//! honest trap, not a silent no-op.
//!
//! Replay is the other half of the contract (D-105 done-criteria): with a
//! trace recorder attached, every bind call is recorded *with its payload* —
//! decoded arguments, results, and the out-buffer bytes a C call wrote — and
//! a machine built over those payloads ([`BindPlayer`]) reproduces the run
//! without ever calling the host again.

use crate::machine::Trap;
use crate::value::Value;
use lattice_lir::lir::{BindFn, LirTy};
use std::collections::VecDeque;

/// One argument as it crosses the boundary, converted from a VM [`Value`] by
/// its erased parameter type. Pointers name live arena storage for the
/// duration of the call; `Bytes` is an owned, NUL-terminated copy the host
/// holds alive across the call (a `CStr` argument has no arena home of its
/// own in the VM's value model).
pub enum BindArg {
    Int(i64),
    UInt(u64),
    Float(f64),
    Bool(bool),
    Ptr(*mut u8),
    Bytes(Vec<u8>),
}

/// One result as it crosses back. The machine converts by the erased result
/// type; a C pointer result is not converted (C1 support is scalar results
/// and `void`), because there is no checked way to adopt foreign storage.
#[derive(Clone, Debug, PartialEq)]
pub enum BindRet {
    Int(i64),
    UInt(u64),
    Float(f64),
    Unit,
}

/// The host side of the C boundary. Implementations resolve `bind.symbol` in
/// `bind.lib` and call it; the machine guarantees the argument shapes follow
/// the erased signature, and the host refuses shapes it cannot call rather
/// than guessing.
pub trait BindHost {
    fn call(&mut self, bind: &BindFn, args: &[BindArg]) -> Result<Vec<BindRet>, String>;
}

/// A host that refuses every crossing: the honest default when the caller
/// (usually `lat run` over a bundle that declares binds) attached none.
pub struct NoBindHost;

impl BindHost for NoBindHost {
    fn call(&mut self, bind: &BindFn, _args: &[BindArg]) -> Result<Vec<BindRet>, String> {
        Err(format!(
            "bind `{}` ({} from lib{}) needs a bind host, which is not attached",
            bind.name, bind.symbol, bind.lib
        ))
    }
}

/// The recorded form of one bind call: everything replay needs to reproduce
/// the crossing without the host. `args` is the canonical encoding of the
/// decoded arguments (pointer arguments by their contents), `rets` the
/// decoded results, `outs` the post-call contents of each pointer argument
/// by argument index.
#[derive(Clone, Debug, PartialEq)]
pub struct RecordedBind {
    pub name: String,
    /// Canonical argument encoding, `;`-joined (see [`encode_call`]).
    pub args: String,
    pub rets: Vec<BindRet>,
    /// `(argument index, contents after the call)` for pointer arguments.
    pub outs: Vec<(usize, Vec<u8>)>,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Option<Vec<u8>> {
    if !s.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    for i in (0..s.len()).step_by(2) {
        out.push(u8::from_str_radix(&s[i..i + 2], 16).ok()?);
    }
    Some(out)
}

/// Encode one decoded argument for the payload. `contents` is the current
/// bytes behind a pointer argument (empty for scalars); the encoding is a
/// pure function of the argument and its erased type, which is what makes
/// the replay-time comparison in [`BindPlayer::take`] meaningful.
pub fn encode_arg(value: &Value, ty: &LirTy, contents: &[u8]) -> String {
    match ty {
        LirTy::Bool => format!("b{}", u8::from(value.as_int().unwrap_or(0) != 0)),
        LirTy::Float { bits } => match value {
            Value::Float(b) => {
                let bits = if *bits == 32 {
                    f32::from_bits(*b as u32).to_bits() as u64
                } else {
                    *b
                };
                format!("f{bits:016x}")
            }
            _ => "f0".into(),
        },
        LirTy::Int { signed, .. } => match value.as_int() {
            Some(i) if *signed => format!("i{i}"),
            Some(i) => format!("u{}", i as u64),
            None => "i0".into(),
        },
        LirTy::Ptr { .. } | LirTy::Arr { .. } | LirTy::Struct { .. } => match value {
            Value::Str(s) => format!("s{}", hex(s.as_bytes())),
            Value::Bytes(b) => format!("s{}", hex(b)),
            _ => format!("p{}:{}", contents.len(), hex(contents)),
        },
        LirTy::Slice { text, .. } => {
            if *text {
                match value {
                    Value::Str(s) => format!("s{}", hex(s.as_bytes())),
                    _ => format!("p{}:{}", contents.len(), hex(contents)),
                }
            } else {
                format!("p{}:{}", contents.len(), hex(contents))
            }
        }
        _ => match value {
            Value::Str(s) => format!("s{}", hex(s.as_bytes())),
            Value::Bytes(b) => format!("s{}", hex(b)),
            _ => format!("p{}:{}", contents.len(), hex(contents)),
        },
    }
}

fn encode_ret(ret: &BindRet) -> String {
    match ret {
        BindRet::Int(i) => format!("i{i}"),
        BindRet::UInt(u) => format!("u{u}"),
        BindRet::Float(f) => format!("f{:016x}", f.to_bits()),
        BindRet::Unit => "v".into(),
    }
}

/// The canonical payload of one recorded bind call:
/// `b1|<name>|<args>|<rets>|<outs>`, with no tab or newline anywhere (a
/// `.latr` line is tab-separated).
pub fn encode_call(rec: &RecordedBind) -> String {
    let outs: Vec<String> = rec
        .outs
        .iter()
        .map(|(idx, bytes)| format!("{idx}={}", hex(bytes)))
        .collect();
    format!(
        "b1|{}|{}|{}|{}",
        rec.name,
        rec.args,
        rec.rets
            .iter()
            .map(encode_ret)
            .collect::<Vec<_>>()
            .join(";"),
        outs.join(";")
    )
}

/// Parse a payload written by [`encode_call`]. `None` on any malformation.
pub fn parse_call(payload: &str) -> Option<RecordedBind> {
    let f: Vec<&str> = payload.split('|').collect();
    if f.len() != 5 || f[0] != "b1" {
        return None;
    }
    let mut rets = Vec::new();
    if !f[3].is_empty() {
        for part in f[3].split(';') {
            rets.push(match part {
                "v" => BindRet::Unit,
                _ => {
                    let tag = part.chars().next()?;
                    let rest = &part[1..];
                    match tag {
                        'i' => BindRet::Int(rest.parse().ok()?),
                        'u' => BindRet::UInt(rest.parse().ok()?),
                        'f' => BindRet::Float(f64::from_bits(u64::from_str_radix(rest, 16).ok()?)),
                        _ => return None,
                    }
                }
            });
        }
    }
    let mut outs = Vec::new();
    if !f[4].is_empty() {
        for part in f[4].split(';') {
            let (idx, bytes) = part.split_once('=')?;
            outs.push((idx.parse().ok()?, unhex(bytes)?));
        }
    }
    Some(RecordedBind {
        name: f[1].to_string(),
        args: f[2].to_string(),
        rets,
        outs,
    })
}

/// The replay side of the boundary: the payloads of one recorded run, in
/// order. A machine with a player attached answers bind calls from the
/// recording and never touches a host; a call the recording does not have,
/// or whose decoded arguments differ from what was recorded, is a trap —
/// replay diverges loudly instead of inventing a result.
pub struct BindPlayer {
    queue: VecDeque<String>,
}

impl BindPlayer {
    pub fn new(payloads: Vec<String>) -> BindPlayer {
        BindPlayer {
            queue: payloads.into(),
        }
    }

    pub fn remaining(&self) -> usize {
        self.queue.len()
    }

    /// Take the next recorded call and check it against the call about to be
    /// made (`expected_args` is the canonical encoding of the current
    /// arguments). On agreement the caller applies `outs` and converts
    /// `rets` exactly as after a live call.
    pub fn take(&mut self, name: &str, expected_args: &str) -> Result<RecordedBind, Trap> {
        let Some(payload) = self.queue.pop_front() else {
            return Err(Trap::Unsupported(format!(
                "bind `{name}` has no recorded call to replay"
            )));
        };
        let rec = parse_call(&payload).ok_or_else(|| {
            Trap::Unsupported(format!("recorded bind payload for `{name}` is malformed"))
        })?;
        if rec.name != name {
            return Err(Trap::Unsupported(format!(
                "bind replay diverged: recorded `{}`, program calls `{name}`",
                rec.name
            )));
        }
        if rec.args != expected_args {
            return Err(Trap::Unsupported(format!(
                "bind replay diverged for `{name}`: arguments differ from the recording"
            )));
        }
        Ok(rec)
    }
}
