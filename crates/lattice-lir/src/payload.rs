//! The binary payload that carries a checked LIR program (`docs/perf/BENCH.md` §2.16,
//! `docs/design/DIRECTION.md` §11).
//!
//! A `.latb` payload is defined by its producer (§11.4 fixes only the version
//! prefix). Two forms exist and they are the same container:
//!
//! * `FORMAT_VERSION=3\n` + source — the loader re-derives Core and LIR and
//!   compares both hashes with the claims. Verifiable, but the frontend runs on
//!   every load (290 of 314 ms on 1000 functions).
//! * [`MAGIC`] + this encoding — the loader decodes the program and checks it
//!   *linearly*: [`verify`] is one pass over the bytes plus one pass over the
//!   decoded program, with no Core, no type inference and no re-erasure.
//!
//! What the payload carries is what a function *is*: strings are interned into one
//! table, and everything derived from the bytes — each function's content address,
//! the call list, the surface types behind the aggregate table — is recomputed at
//! load instead of transported. A tampered body therefore changes its derived
//! address, and the container's `lir_hash` claim stops matching (`docs/perf/BENCH.md`
//! §2.17 measures what this is worth).
//!
//! The anchor moves from "recompute `erase(core)`" to "validate what arrived", so
//! what the validator refuses is the whole question. It checks:
//!
//! * canonicality — re-encoding the decoded program reproduces the bytes, so one
//!   program has exactly one spelling (no alternate varint widths, no reordered
//!   tables, nothing to hide a second reading in);
//! * SSA and control flow — every value is defined once, every read is defined
//!   before it, every edge names a region that exists, and a return has the arity
//!   the signature declares;
//! * types — no `Erased` in a payload (it is not encodable), every `Ptr` points at
//!   a sized type, every `Arr` has a computable size, and every `Struct` used by a
//!   value has an entry in the aggregate table whose size and alignment agree with
//!   the type that names it.
//!
//! What it does *not* check, and what that costs: the payload is not proven to be
//! the erasure of any Core program (`erase(core) == lir` is not re-derived — that
//! is the price of not shipping the frontend), and instruction operands are not
//! type-checked against each other beyond well-formedness. Both are properties of
//! the *producer*, and a hostile producer is exactly what this validator refuses
//! to trust: it may only deliver programs whose local invariants hold, which is
//! the same guarantee a wasm validator gives.

use crate::lir::{
    Agg, FfiParamMode, LirField, LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy, LirValue,
};
use lattice_ast::core::{Decay, FloatTy, LitVal, ReduceOrder, RegionId};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::collections::{BTreeMap, BTreeSet};

/// The payload prefix of the LIR form. Distinct from `FORMAT_VERSION=3`, so a
/// loader never has to guess which form it holds. Version 3 encodes a float
/// type by its format (`FloatTy`), not by width: version 2's width byte could
/// not tell binary16 from bfloat16 apart (D-13), so a v2 body is refused
/// rather than guessed at. Version 4 appends an `address` flag to `Field`
/// (opcode 18): whether the result is the field's address (a borrow) or
/// its stored value — v3 spelled the two identically (D-31 successor fix,
/// 2026-12-30), so a v3 body is refused rather than guessed at. Version 5
/// adds the `Suspend` terminator (tag 5, D-104 phase 2): a v4 body cannot
/// spell a segment cut, so it is refused rather than guessed at.
pub const MAGIC: &[u8] = b"LATTICE_LIR=5\n";

fn float_tag(kind: FloatTy) -> u8 {
    match kind {
        FloatTy::F16 => 0,
        FloatTy::BF16 => 1,
        FloatTy::F32 => 2,
        FloatTy::F64 => 3,
    }
}

fn float_kind(tag: u8) -> Result<FloatTy, Diagnostic> {
    Ok(match tag {
        0 => FloatTy::F16,
        1 => FloatTy::BF16,
        2 => FloatTy::F32,
        3 => FloatTy::F64,
        other => return Err(unknown(other, "float kind")),
    })
}

fn bad(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::Bundle, Span::dummy(), message.into()).with_subcode("PAYLOAD")
}

fn truncated() -> Diagnostic {
    bad("LIR payload ends in the middle of a value").with_subcode("PAYLOAD_TRUNCATED")
}

fn unknown(tag: u8, what: &str) -> Diagnostic {
    bad(format!("LIR payload has unknown {what} tag {tag}")).with_subcode("PAYLOAD_TAG")
}

// ---------------------------------------------------------------------------
// Encoding
// ---------------------------------------------------------------------------

/// A writer for the canonical encoding: little-endian varints and byte strings,
/// nothing implementation-dependent (no `usize`, no `Display`, no map order).
/// A writer for the body of the payload.
///
/// Strings are interned rather than repeated: each distinct string is written once
/// into a table and every occurrence becomes an index. Instruction names
/// (`addNocheck`), region labels (`y1`), types' struct names and call targets are
/// the same few dozen strings over and over, so this is where most of the payload
/// used to go (`docs/perf/BENCH.md` §2.17).
///
/// The table is in first-seen order, which is a property of the traversal and not
/// of a hash map: re-encoding a decoded program visits the same fields in the same
/// order and registers the same strings, so the canonicality check keeps holding.
#[derive(Default)]
struct W {
    out: Vec<u8>,
    table: Vec<String>,
    index: BTreeMap<String, u32>,
}

impl W {
    fn u64(&mut self, mut v: u64) {
        loop {
            let byte = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.out.push(byte);
                return;
            }
            self.out.push(byte | 0x80);
        }
    }
    fn u32(&mut self, v: u32) {
        self.u64(v as u64);
    }
    fn u128(&mut self, mut v: u128) {
        loop {
            let byte = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.out.push(byte);
                return;
            }
            self.out.push(byte | 0x80);
        }
    }
    fn i128(&mut self, v: i128) {
        // Zigzag, so small negative literals stay one byte.
        let z = ((v << 1) ^ (v >> 127)) as u128;
        self.u128(z);
    }
    fn f64(&mut self, v: f64) {
        // The bit pattern, not the printing: `NaN` must round-trip.
        self.out.extend_from_slice(&v.to_bits().to_le_bytes());
    }
    fn u8(&mut self, v: u8) {
        self.out.push(v);
    }
    fn bool(&mut self, v: bool) {
        self.out.push(u8::from(v));
    }
    /// A reference to the string table.
    fn str(&mut self, s: &str) {
        let index = match self.index.get(s) {
            Some(index) => *index,
            None => {
                let index = self.table.len() as u32;
                self.table.push(s.to_string());
                self.index.insert(s.to_string(), index);
                index
            }
        };
        self.u32(index);
    }
    /// The bytes of a table entry: length, then content, never an index.
    fn str_raw(&mut self, s: &str) {
        self.u32(s.len() as u32);
        self.out.extend_from_slice(s.as_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.out.extend_from_slice(b);
    }
    fn values(&mut self, v: &[LirValue]) {
        self.u32(v.len() as u32);
        for x in v {
            self.u32(*x);
        }
    }
    fn ty(&mut self, ty: &LirTy) -> Result<(), Diagnostic> {
        match ty {
            LirTy::Unit => self.u8(0),
            LirTy::Bool => self.u8(1),
            LirTy::Int { bits, signed } => {
                self.u8(2);
                self.u8(*bits);
                self.bool(*signed);
            }
            LirTy::Float { kind } => {
                self.u8(3);
                self.u8(float_tag(*kind));
            }
            LirTy::Ptr { to, mutable } => {
                self.u8(4);
                self.ty(to)?;
                self.bool(*mutable);
            }
            LirTy::Slice {
                elem,
                mutable,
                text,
            } => {
                self.u8(5);
                self.ty(elem)?;
                self.bool(*mutable);
                self.bool(*text);
            }
            LirTy::Arr { elem, len } => {
                self.u8(6);
                self.ty(elem)?;
                self.u32(*len);
            }
            LirTy::Struct { name, size, align } => {
                self.u8(7);
                self.str(name);
                self.u32(*size);
                self.u32(*align);
            }
            LirTy::Fn { sig } => {
                self.u8(8);
                self.u32(*sig);
            }
            // An erased type is not a payload type: encoding one would ship a
            // value that has no representation, so the producer must not have one.
            LirTy::Erased => {
                return Err(bad("erased type in a LIR payload").with_subcode("PAYLOAD_TYPE"))
            }
        }
        Ok(())
    }
    fn ty_opt(&mut self, ty: &Option<LirTy>) -> Result<(), Diagnostic> {
        match ty {
            Some(t) => {
                self.bool(true);
                self.ty(t)
            }
            None => {
                self.bool(false);
                Ok(())
            }
        }
    }
    fn slots(&mut self, v: &[(LirValue, LirTy)]) -> Result<(), Diagnostic> {
        self.u32(v.len() as u32);
        for (value, ty) in v {
            self.u32(*value);
            self.ty(ty)?;
        }
        Ok(())
    }
    fn lit(&mut self, v: &LitVal) {
        match v {
            LitVal::Int(i) => {
                self.u8(0);
                self.i128(*i);
            }
            LitVal::Float(f) => {
                self.u8(1);
                self.f64(*f);
            }
            LitVal::Bool(b) => {
                self.u8(2);
                self.bool(*b);
            }
            LitVal::Str(s) => {
                self.u8(3);
                self.str(s);
            }
            LitVal::Bytes(b) => {
                self.u8(4);
                self.bytes(b);
            }
            LitVal::Char(c) => {
                self.u8(5);
                self.u32(*c as u32);
            }
            LitVal::Hash(h) => {
                self.u8(6);
                self.str(h);
            }
            LitVal::Unit => self.u8(7),
            LitVal::Sym(s) => {
                self.u8(8);
                self.str(s);
            }
        }
    }
    fn fields(&mut self, v: &[LirField]) -> Result<(), Diagnostic> {
        self.u32(v.len() as u32);
        for f in v {
            self.u32(f.offset);
            self.ty(&f.ty)?;
        }
        Ok(())
    }
    fn instr(&mut self, ins: &LirInstr) -> Result<(), Diagnostic> {
        match ins {
            // Indirect calls (D-93). The callee is a word whose meaning is the
            // program's function table, so the encoding carries the symbol and
            // the signature, and `verify` checks the whole-program agreement rule
            // (`fnptr::check_agreement`) over the decoded program — the payload is
            // checked as a program, not instruction by instruction.
            LirInstr::FnAddr { symbol, ty } => {
                self.u8(30);
                self.str(symbol);
                self.ty(ty)?;
            }
            LirInstr::CallValue { callee, args, rets } => {
                self.u8(31);
                self.u32(*callee);
                self.slots(args)?;
                self.u32(rets.len() as u32);
                for ty in rets {
                    self.ty(ty)?;
                }
            }
            LirInstr::Const(lit, ty) => {
                self.u8(0);
                self.lit(lit);
                self.ty(ty)?;
            }
            LirInstr::Copy(v) => {
                self.u8(1);
                self.u32(*v);
            }
            LirInstr::Bin { op, lhs, rhs, ty } => {
                self.u8(2);
                self.str(op);
                self.u32(*lhs);
                self.u32(*rhs);
                self.ty(ty)?;
            }
            LirInstr::BinK {
                op,
                lhs,
                k,
                lit_ty,
                ty,
            } => {
                self.u8(3);
                self.str(op);
                self.u32(*lhs);
                self.lit(k);
                self.ty(lit_ty)?;
                self.ty(ty)?;
            }
            LirInstr::Tern {
                op,
                lhs,
                rhs,
                addend,
                ty,
            } => {
                self.u8(4);
                self.str(op);
                self.u32(*lhs);
                self.u32(*rhs);
                self.u32(*addend);
                self.ty(ty)?;
            }
            LirInstr::Un { op, operand, ty } => {
                self.u8(5);
                self.str(op);
                self.u32(*operand);
                self.ty(ty)?;
            }
            LirInstr::Cast { from, to, value } => {
                self.u8(6);
                self.ty(from)?;
                self.ty(to)?;
                self.u32(*value);
            }
            LirInstr::Alloca { ty, align } => {
                self.u8(7);
                self.ty(ty)?;
                self.u32(*align);
            }
            LirInstr::Alloc { ty, count } => {
                self.u8(8);
                self.ty(ty)?;
                self.u32(*count);
            }
            LirInstr::Free(v) => {
                self.u8(9);
                self.u32(*v);
            }
            LirInstr::Offset { base, index, ty } => {
                self.u8(10);
                self.u32(*base);
                self.u32(*index);
                self.ty(ty)?;
            }
            LirInstr::MakeSlice {
                base,
                begin,
                end,
                elem,
                text,
            } => {
                self.u8(11);
                self.u32(*base);
                self.u32(*begin);
                self.u32(*end);
                self.ty(elem)?;
                self.bool(*text);
            }
            LirInstr::SliceAt {
                base,
                begin,
                length,
                elem,
                text,
            } => {
                self.u8(12);
                self.u32(*base);
                self.u32(*begin);
                self.u32(*length);
                self.ty(elem)?;
                self.bool(*text);
            }
            LirInstr::Load { ptr, index, ty } => {
                self.u8(13);
                self.u32(*ptr);
                self.u32(*index);
                self.ty(ty)?;
            }
            LirInstr::Store {
                ptr,
                index,
                value,
                ty,
            } => {
                self.u8(14);
                self.u32(*ptr);
                self.u32(*index);
                self.u32(*value);
                self.ty(ty)?;
            }
            LirInstr::Update {
                ptr,
                index,
                value,
                ty,
                result,
            } => {
                self.u8(15);
                self.u32(*ptr);
                self.u32(*index);
                self.u32(*value);
                self.ty(ty)?;
                self.ty(result)?;
            }
            LirInstr::Len(v) => {
                self.u8(16);
                self.u32(*v);
            }
            LirInstr::Construct {
                ty,
                variant,
                nargs,
                args,
                fields,
            } => {
                self.u8(17);
                self.ty(ty)?;
                match variant {
                    Some(v) => {
                        self.bool(true);
                        self.str(v);
                    }
                    None => self.bool(false),
                }
                self.u32(*nargs);
                self.values(args);
                self.fields(fields)?;
            }
            LirInstr::Field {
                base,
                index,
                ty,
                offset,
                address,
            } => {
                self.u8(18);
                self.u32(*base);
                self.u32(*index);
                self.ty(ty)?;
                self.u32(*offset);
                self.bool(*address);
            }
            LirInstr::FieldStore {
                base,
                index,
                ty,
                offset,
                value,
            } => {
                self.u8(19);
                self.u32(*base);
                self.u32(*index);
                self.ty(ty)?;
                self.u32(*offset);
                self.u32(*value);
            }
            LirInstr::Call {
                target,
                args,
                rets,
                aggregate,
            } => {
                self.u8(20);
                self.str(target);
                self.slots(args)?;
                self.u32(rets.len() as u32);
                for ty in rets {
                    self.ty(ty)?;
                }
                self.bool(*aggregate);
            }
            LirInstr::CopyArr { src, ty } => {
                self.u8(29);
                self.u32(*src);
                self.ty(ty)?;
            }
            LirInstr::Zeroize(v) => {
                self.u8(21);
                self.u32(*v);
            }
            LirInstr::Reduce {
                op,
                args,
                order,
                ty,
            } => {
                self.u8(22);
                self.str(op);
                self.values(args);
                self.u8(match order {
                    ReduceOrder::Seq => 0,
                    ReduceOrder::Tree => 1,
                });
                self.ty(ty)?;
            }
            LirInstr::Runtime { primitive, args } => {
                self.u8(23);
                self.str(primitive);
                self.values(args);
            }
            LirInstr::FfiCall {
                symbol,
                lib,
                cap,
                replayable,
                args,
                params,
                modes,
                rets,
                outs,
                passes,
            } => {
                self.u8(28);
                self.str(symbol);
                self.str(lib);
                self.bool(cap.is_some());
                if let Some(cap) = cap {
                    self.str(cap);
                }
                self.bool(*replayable);
                self.values(args);
                self.u32(params.len() as u32);
                for ty in params {
                    self.ty(ty)?;
                }
                self.u32(modes.len() as u32);
                for mode in modes {
                    self.u8(match mode {
                        FfiParamMode::Value => 0,
                        FfiParamMode::RefCell => 1,
                        FfiParamMode::PtrDirect => 2,
                        FfiParamMode::HandleDeref => 3,
                    });
                }
                self.u32(rets.len() as u32);
                for ty in rets {
                    self.ty(ty)?;
                }
                self.u32(outs.len() as u32);
                for i in outs {
                    self.u32(*i);
                }
                self.u32(passes.len() as u32);
                for i in passes {
                    self.u32(*i);
                }
            }
            LirInstr::FoldBegin { decay, state_slots } => {
                self.u8(24);
                self.u8(match decay {
                    Decay::Linear => 0,
                    Decay::Half => 1,
                });
                self.u32(*state_slots);
            }
            LirInstr::FoldNext { state_slots } => {
                self.u8(25);
                self.u32(*state_slots);
            }
            LirInstr::ParJoin { lanes } => {
                self.u8(26);
                self.u32(*lanes);
            }
            LirInstr::ValuedParJoin {
                lanes,
                args,
                ty,
                fields,
            } => {
                self.u8(27);
                self.u32(*lanes);
                self.values(args);
                self.ty_opt(ty)?;
                self.fields(fields)?;
            }
        }
        Ok(())
    }
    fn term(&mut self, t: &LirTerm) -> Result<(), Diagnostic> {
        match t {
            LirTerm::Br {
                cond,
                then_args,
                then_region,
                else_args,
                else_region,
            } => {
                self.u8(0);
                self.u32(*cond);
                self.values(then_args);
                self.u32(*then_region);
                self.values(else_args);
                self.u32(*else_region);
            }
            LirTerm::Jmp { target, args } => {
                self.u8(1);
                self.u32(*target);
                self.values(args);
            }
            LirTerm::Ret(values, out_params) => {
                self.u8(2);
                self.values(values);
                self.u32(out_params.len() as u32);
                for (index, value) in out_params {
                    self.u32(*index);
                    self.u32(*value);
                }
            }
            LirTerm::PollPending(state) => {
                self.u8(3);
                self.u32(*state);
            }
            LirTerm::Suspend { target, args } => {
                self.u8(5);
                self.u32(*target);
                self.values(args);
            }
            LirTerm::Yield {
                values,
                target,
                args,
            } => {
                self.u8(6);
                self.values(values);
                self.u32(*target);
                self.values(args);
            }
            LirTerm::Unreachable => self.u8(4),
        }
        Ok(())
    }
    fn region(&mut self, r: &LirRegion) -> Result<(), Diagnostic> {
        self.u32(r.id);
        self.str(&r.label);
        self.slots(&r.params)?;
        self.u32(r.instrs.len() as u32);
        for ins in &r.instrs {
            self.instr(ins)?;
        }
        self.u32(r.results.len() as u32);
        for result in &r.results {
            match result {
                Some(v) => {
                    self.bool(true);
                    self.u32(*v);
                }
                None => self.bool(false),
            }
        }
        self.term(&r.term)
    }
    /// A function is written as what it *is*, not as what is derived from it.
    ///
    /// `hash` is the content address of the body, `core_hash` is provenance from
    /// the frontend, and `calls` is the de-duplicated list of `Call` targets in the
    /// regions: all three are functions of the bytes below, so carrying them is
    /// carrying the same information twice. The addresses are two of the largest
    /// fields in a function — 64 bytes — which is why leaving them out is most of
    /// the size win (`docs/perf/BENCH.md` §2.17).
    fn function(&mut self, f: &LirFn) -> Result<(), Diagnostic> {
        self.str(&f.name);
        self.slots(&f.params)?;
        self.u32(f.rets.len() as u32);
        for ty in &f.rets {
            self.ty(ty)?;
        }
        self.u32(f.entry);
        self.bool(f.is_poll);
        self.u32(f.state_slots.len() as u32);
        for (name, offset, ty) in &f.state_slots {
            self.str(name);
            self.u32(*offset);
            self.ty(ty)?;
        }
        self.u32(f.regions.len() as u32);
        for r in &f.regions {
            self.region(r)?;
        }
        Ok(())
    }
}

/// Encode a program into the LIR payload form (without [`MAGIC`]; the container
/// prepends it).
///
/// Fails on an erased type: a payload that carries one would describe a value
/// with no representation, and the loader could not check anything about it.
pub fn encode(program: &LirProgram) -> Result<Vec<u8>, Diagnostic> {
    let mut w = W::default();
    w.u32(program.functions.len() as u32);
    for f in &program.functions {
        w.function(f)?;
    }
    // The aggregate table is a map: sorted by name, so its encoding is canonical.
    w.u32(program.aggregates.len() as u32);
    for (name, agg) in &program.aggregates {
        w.str(name);
        w.bool(agg.repr_c);
        w.u32(agg.fields.len() as u32);
        for (offset, ty) in &agg.fields {
            w.u32(*offset);
            w.ty(ty)?;
        }
    }
    // The table first, then the body that refers to it.
    let mut head = W::default();
    head.u32(w.table.len() as u32);
    for entry in &w.table {
        head.str_raw(entry);
    }
    let mut out = head.out;
    out.extend_from_slice(&w.out);
    Ok(out)
}

// ---------------------------------------------------------------------------
// Decoding
// ---------------------------------------------------------------------------

struct R<'a> {
    b: &'a [u8],
    at: usize,
    /// The interned strings this body refers to by index.
    table: Vec<String>,
}

impl<'a> R<'a> {
    /// A reader positioned after the string table.
    fn new(b: &'a [u8], table: Vec<String>) -> R<'a> {
        R { b, at: 0, table }
    }
    fn done(&self) -> bool {
        self.at >= self.b.len()
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], Diagnostic> {
        if self.at + n > self.b.len() {
            return Err(truncated());
        }
        let out = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(out)
    }
    fn u8(&mut self) -> Result<u8, Diagnostic> {
        Ok(self.take(1)?[0])
    }
    fn u64(&mut self) -> Result<u64, Diagnostic> {
        let mut out: u64 = 0;
        let mut shift = 0;
        loop {
            if shift > 63 {
                return Err(
                    bad("varint wider than 64 bits in a LIR payload").with_subcode("PAYLOAD_TAG")
                );
            }
            let byte = self.u8()?;
            out |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }
    fn u32(&mut self) -> Result<u32, Diagnostic> {
        let v = self.u64()?;
        u32::try_from(v)
            .map_err(|_| bad("varint out of range for a u32").with_subcode("PAYLOAD_TAG"))
    }
    fn u128(&mut self) -> Result<u128, Diagnostic> {
        let mut out: u128 = 0;
        let mut shift = 0;
        loop {
            if shift > 127 {
                return Err(
                    bad("varint wider than 128 bits in a LIR payload").with_subcode("PAYLOAD_TAG")
                );
            }
            let byte = self.u8()?;
            out |= u128::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }
    fn i128(&mut self) -> Result<i128, Diagnostic> {
        let z = self.u128()?;
        Ok(((z >> 1) as i128) ^ -((z & 1) as i128))
    }
    fn f64(&mut self) -> Result<f64, Diagnostic> {
        let bytes = self.take(8)?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(bytes);
        Ok(f64::from_bits(u64::from_le_bytes(arr)))
    }
    fn bool(&mut self) -> Result<bool, Diagnostic> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => {
                Err(bad(format!("boolean byte {other} in a LIR payload"))
                    .with_subcode("PAYLOAD_TAG"))
            }
        }
    }
    /// A reference to the string table.
    fn str(&mut self) -> Result<String, Diagnostic> {
        let index = self.u32()? as usize;
        self.table.get(index).cloned().ok_or_else(|| {
            bad(format!(
                "string index {index} is outside the payload's table"
            ))
            .with_subcode("PAYLOAD_TAG")
        })
    }
    /// The bytes of a table entry: length, then content.
    fn str_raw(&mut self) -> Result<String, Diagnostic> {
        let n = self.u32()? as usize;
        let bytes = self.take(n)?;
        String::from_utf8(bytes.to_vec())
            .map_err(|_| bad("string in a LIR payload is not UTF-8").with_subcode("PAYLOAD_TAG"))
    }
    fn bytes(&mut self) -> Result<Vec<u8>, Diagnostic> {
        let n = self.u32()? as usize;
        Ok(self.take(n)?.to_vec())
    }
    fn values(&mut self) -> Result<Vec<LirValue>, Diagnostic> {
        let n = self.u32()? as usize;
        if n > self.b.len() {
            return Err(truncated());
        }
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.u32()?);
        }
        Ok(out)
    }
    fn slots(&mut self) -> Result<Vec<(LirValue, LirTy)>, Diagnostic> {
        let n = self.u32()? as usize;
        if n > self.b.len() {
            return Err(truncated());
        }
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let value = self.u32()?;
            let ty = self.ty()?;
            out.push((value, ty));
        }
        Ok(out)
    }
    fn ty(&mut self) -> Result<LirTy, Diagnostic> {
        Ok(match self.u8()? {
            0 => LirTy::Unit,
            1 => LirTy::Bool,
            2 => LirTy::Int {
                bits: self.u8()?,
                signed: self.bool()?,
            },
            3 => LirTy::Float {
                kind: float_kind(self.u8()?)?,
            },
            4 => {
                let to = Box::new(self.ty()?);
                LirTy::Ptr {
                    to,
                    mutable: self.bool()?,
                }
            }
            5 => {
                let elem = Box::new(self.ty()?);
                LirTy::Slice {
                    elem,
                    mutable: self.bool()?,
                    text: self.bool()?,
                }
            }
            6 => {
                let elem = Box::new(self.ty()?);
                LirTy::Arr {
                    elem,
                    len: self.u32()?,
                }
            }
            7 => LirTy::Struct {
                name: self.str()?,
                size: self.u32()?,
                align: self.u32()?,
            },
            8 => LirTy::Fn { sig: self.u32()? },
            other => return Err(unknown(other, "type")),
        })
    }
    fn ty_opt(&mut self) -> Result<Option<LirTy>, Diagnostic> {
        if self.bool()? {
            Ok(Some(self.ty()?))
        } else {
            Ok(None)
        }
    }
    fn lit(&mut self) -> Result<LitVal, Diagnostic> {
        Ok(match self.u8()? {
            0 => LitVal::Int(self.i128()?),
            1 => LitVal::Float(self.f64()?),
            2 => LitVal::Bool(self.bool()?),
            3 => LitVal::Str(self.str()?),
            4 => LitVal::Bytes(self.bytes()?),
            5 => {
                let c = self.u32()?;
                LitVal::Char(char::from_u32(c).ok_or_else(|| {
                    bad(format!("`{c}` is not a character")).with_subcode("PAYLOAD_TAG")
                })?)
            }
            6 => LitVal::Hash(self.str()?),
            7 => LitVal::Unit,
            8 => LitVal::Sym(self.str()?),
            other => return Err(unknown(other, "literal")),
        })
    }
    fn fields(&mut self) -> Result<Vec<LirField>, Diagnostic> {
        let n = self.u32()? as usize;
        if n > self.b.len() {
            return Err(truncated());
        }
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let offset = self.u32()?;
            let ty = self.ty()?;
            out.push(LirField { offset, ty });
        }
        Ok(out)
    }
    fn instr(&mut self) -> Result<LirInstr, Diagnostic> {
        Ok(match self.u8()? {
            0 => LirInstr::Const(self.lit()?, self.ty()?),
            1 => LirInstr::Copy(self.u32()?),
            2 => LirInstr::Bin {
                op: self.str()?,
                lhs: self.u32()?,
                rhs: self.u32()?,
                ty: self.ty()?,
            },
            3 => LirInstr::BinK {
                op: self.str()?,
                lhs: self.u32()?,
                k: self.lit()?,
                lit_ty: self.ty()?,
                ty: self.ty()?,
            },
            4 => LirInstr::Tern {
                op: self.str()?,
                lhs: self.u32()?,
                rhs: self.u32()?,
                addend: self.u32()?,
                ty: self.ty()?,
            },
            5 => LirInstr::Un {
                op: self.str()?,
                operand: self.u32()?,
                ty: self.ty()?,
            },
            6 => LirInstr::Cast {
                from: self.ty()?,
                to: self.ty()?,
                value: self.u32()?,
            },
            7 => LirInstr::Alloca {
                ty: self.ty()?,
                align: self.u32()?,
            },
            8 => LirInstr::Alloc {
                ty: self.ty()?,
                count: self.u32()?,
            },
            9 => LirInstr::Free(self.u32()?),
            10 => LirInstr::Offset {
                base: self.u32()?,
                index: self.u32()?,
                ty: self.ty()?,
            },
            11 => LirInstr::MakeSlice {
                base: self.u32()?,
                begin: self.u32()?,
                end: self.u32()?,
                elem: self.ty()?,
                text: self.bool()?,
            },
            12 => LirInstr::SliceAt {
                base: self.u32()?,
                begin: self.u32()?,
                length: self.u32()?,
                elem: self.ty()?,
                text: self.bool()?,
            },
            13 => LirInstr::Load {
                ptr: self.u32()?,
                index: self.u32()?,
                ty: self.ty()?,
            },
            14 => LirInstr::Store {
                ptr: self.u32()?,
                index: self.u32()?,
                value: self.u32()?,
                ty: self.ty()?,
            },
            15 => LirInstr::Update {
                ptr: self.u32()?,
                index: self.u32()?,
                value: self.u32()?,
                ty: self.ty()?,
                result: self.ty()?,
            },
            16 => LirInstr::Len(self.u32()?),
            17 => {
                let ty = self.ty()?;
                let variant = if self.bool()? {
                    Some(self.str()?)
                } else {
                    None
                };
                LirInstr::Construct {
                    ty,
                    variant,
                    nargs: self.u32()?,
                    args: self.values()?,
                    fields: self.fields()?,
                }
            }
            18 => LirInstr::Field {
                base: self.u32()?,
                index: self.u32()?,
                ty: self.ty()?,
                offset: self.u32()?,
                address: self.bool()?,
            },
            19 => LirInstr::FieldStore {
                base: self.u32()?,
                index: self.u32()?,
                ty: self.ty()?,
                offset: self.u32()?,
                value: self.u32()?,
            },
            20 => {
                let target = self.str()?;
                let args = self.slots()?;
                let n = self.u32()? as usize;
                if n > self.b.len() {
                    return Err(truncated());
                }
                let mut rets = Vec::with_capacity(n);
                for _ in 0..n {
                    rets.push(self.ty()?);
                }
                LirInstr::Call {
                    target,
                    args,
                    rets,
                    aggregate: self.bool()?,
                }
            }
            30 => LirInstr::FnAddr {
                symbol: self.str()?,
                ty: self.ty()?,
            },
            31 => {
                let callee = self.u32()?;
                let args = self.slots()?;
                let n = self.u32()? as usize;
                if n > self.b.len() {
                    return Err(truncated());
                }
                let mut rets = Vec::with_capacity(n);
                for _ in 0..n {
                    rets.push(self.ty()?);
                }
                LirInstr::CallValue { callee, args, rets }
            }
            29 => LirInstr::CopyArr {
                src: self.u32()?,
                ty: self.ty()?,
            },
            21 => LirInstr::Zeroize(self.u32()?),
            22 => {
                let op = self.str()?;
                let args = self.values()?;
                let order = match self.u8()? {
                    0 => ReduceOrder::Seq,
                    1 => ReduceOrder::Tree,
                    other => return Err(unknown(other, "reduction order")),
                };
                LirInstr::Reduce {
                    op,
                    args,
                    order,
                    ty: self.ty()?,
                }
            }
            23 => LirInstr::Runtime {
                primitive: self.str()?,
                args: self.values()?,
            },
            28 => {
                let symbol = self.str()?;
                let lib = self.str()?;
                let cap = if self.bool()? {
                    Some(self.str()?)
                } else {
                    None
                };
                let replayable = self.bool()?;
                let args = self.values()?;
                let nparams = self.u32()? as usize;
                let mut params = Vec::with_capacity(nparams);
                for _ in 0..nparams {
                    params.push(self.ty()?);
                }
                let nmodes = self.u32()? as usize;
                let mut modes = Vec::with_capacity(nmodes);
                for _ in 0..nmodes {
                    modes.push(match self.u8()? {
                        0 => FfiParamMode::Value,
                        1 => FfiParamMode::RefCell,
                        2 => FfiParamMode::PtrDirect,
                        3 => FfiParamMode::HandleDeref,
                        other => return Err(unknown(other, "ffi parameter mode")),
                    });
                }
                let nrets = self.u32()? as usize;
                let mut rets = Vec::with_capacity(nrets);
                for _ in 0..nrets {
                    rets.push(self.ty()?);
                }
                let nouts = self.u32()? as usize;
                let mut outs = Vec::with_capacity(nouts);
                for _ in 0..nouts {
                    outs.push(self.u32()?);
                }
                let npasses = self.u32()? as usize;
                let mut passes = Vec::with_capacity(npasses);
                for _ in 0..npasses {
                    passes.push(self.u32()?);
                }
                LirInstr::FfiCall {
                    symbol,
                    lib,
                    cap,
                    replayable,
                    args,
                    params,
                    modes,
                    rets,
                    outs,
                    passes,
                }
            }
            24 => {
                let decay = match self.u8()? {
                    0 => Decay::Linear,
                    1 => Decay::Half,
                    other => return Err(unknown(other, "decay")),
                };
                LirInstr::FoldBegin {
                    decay,
                    state_slots: self.u32()?,
                }
            }
            25 => LirInstr::FoldNext {
                state_slots: self.u32()?,
            },
            26 => LirInstr::ParJoin { lanes: self.u32()? },
            27 => LirInstr::ValuedParJoin {
                lanes: self.u32()?,
                args: self.values()?,
                ty: self.ty_opt()?,
                fields: self.fields()?,
            },
            other => return Err(unknown(other, "instruction")),
        })
    }
    fn term(&mut self) -> Result<LirTerm, Diagnostic> {
        Ok(match self.u8()? {
            0 => LirTerm::Br {
                cond: self.u32()?,
                then_args: self.values()?,
                then_region: self.u32()?,
                else_args: self.values()?,
                else_region: self.u32()?,
            },
            1 => LirTerm::Jmp {
                target: self.u32()?,
                args: self.values()?,
            },
            2 => {
                let values = self.values()?;
                let n = self.u32()? as usize;
                if n > self.b.len() {
                    return Err(truncated());
                }
                let mut out_params = Vec::with_capacity(n);
                for _ in 0..n {
                    let index = self.u32()?;
                    let value = self.u32()?;
                    out_params.push((index, value));
                }
                LirTerm::Ret(values, out_params)
            }
            3 => LirTerm::PollPending(self.u32()?),
            4 => LirTerm::Unreachable,
            5 => LirTerm::Suspend {
                target: self.u32()?,
                args: self.values()?,
            },
            6 => LirTerm::Yield {
                values: self.values()?,
                target: self.u32()?,
                args: self.values()?,
            },
            other => return Err(unknown(other, "terminator")),
        })
    }
    fn region(&mut self) -> Result<LirRegion, Diagnostic> {
        let id: RegionId = self.u32()?;
        let label = self.str()?;
        let params = self.slots()?;
        let ninstrs = self.u32()? as usize;
        if ninstrs > self.b.len() {
            return Err(truncated());
        }
        let mut instrs = Vec::with_capacity(ninstrs);
        for _ in 0..ninstrs {
            instrs.push(self.instr()?);
        }
        let nresults = self.u32()? as usize;
        if nresults > self.b.len() {
            return Err(truncated());
        }
        let mut results = Vec::with_capacity(nresults);
        for _ in 0..nresults {
            results.push(if self.bool()? {
                Some(self.u32()?)
            } else {
                None
            });
        }
        let term = self.term()?;
        Ok(LirRegion {
            id,
            label,
            params,
            instrs,
            results,
            term,
        })
    }
    fn function(&mut self) -> Result<LirFn, Diagnostic> {
        let name = self.str()?;
        let params = self.slots()?;
        let nrets = self.u32()? as usize;
        if nrets > self.b.len() {
            return Err(truncated());
        }
        let mut rets = Vec::with_capacity(nrets);
        for _ in 0..nrets {
            rets.push(self.ty()?);
        }
        let entry = self.u32()?;
        let is_poll = self.bool()?;
        let nslots = self.u32()? as usize;
        if nslots > self.b.len() {
            return Err(truncated());
        }
        let mut state_slots = Vec::with_capacity(nslots);
        for _ in 0..nslots {
            let name = self.str()?;
            let offset = self.u32()?;
            let ty = self.ty()?;
            state_slots.push((name, offset, ty));
        }
        let nregions = self.u32()? as usize;
        if nregions > self.b.len() {
            return Err(truncated());
        }
        let mut regions = Vec::with_capacity(nregions);
        for _ in 0..nregions {
            regions.push(self.region()?);
        }
        // The three derived fields, back from the bytes: the call list is the
        // de-duplicated `Call` targets in region order (exactly what erasure
        // builds), and the content address is the hash of the canonical form the
        // decoded bodies give. Provenance is not in the payload at all — a
        // bundle's provenance is the container's `canonical_hash` claim.
        let mut calls: Vec<String> = Vec::new();
        for region in &regions {
            for ins in &region.instrs {
                if let LirInstr::Call { target, .. } = ins {
                    if !calls.contains(target) {
                        calls.push(target.clone());
                    }
                }
            }
        }
        let mut function = LirFn {
            name,
            core_hash: lattice_ast::Hash::zero(),
            hash: lattice_ast::Hash::zero(),
            params,
            rets,
            entry,
            regions,
            is_poll,
            state_slots,
            calls,
        };
        function.compute_hash();
        Ok(function)
    }
}

/// Decode the body of a LIR payload (after [`MAGIC`]).
///
/// Decoding is structural: it rejects anything it cannot read exactly, but the
/// answer to "is this program well formed" is [`verify`], which the loader must
/// call. Trailing bytes are refused rather than ignored — a payload that decodes
/// with something left over is not canonical.
pub fn decode(bytes: &[u8]) -> Result<LirProgram, Diagnostic> {
    let mut head = R {
        b: bytes,
        at: 0,
        table: Vec::new(),
    };
    let nstrings = head.u32()? as usize;
    if nstrings > head.b.len() {
        return Err(truncated());
    }
    let mut table = Vec::with_capacity(nstrings);
    for _ in 0..nstrings {
        table.push(head.str_raw()?);
    }
    let mut r = R::new(&bytes[head.at..], table);
    let nfunctions = r.u32()? as usize;
    if nfunctions > r.b.len() {
        return Err(truncated());
    }
    let mut functions = Vec::with_capacity(nfunctions);
    for _ in 0..nfunctions {
        functions.push(r.function()?);
    }
    let naggs = r.u32()? as usize;
    if naggs > r.b.len() {
        return Err(truncated());
    }
    let mut aggregates = BTreeMap::new();
    for _ in 0..naggs {
        let name = r.str()?;
        let repr_c = r.bool()?;
        let nfields = r.u32()? as usize;
        if nfields > r.b.len() {
            return Err(truncated());
        }
        let mut fields = Vec::with_capacity(nfields);
        for _ in 0..nfields {
            let offset = r.u32()?;
            let ty = r.ty()?;
            fields.push((offset, ty));
        }
        if aggregates.insert(name, Agg { repr_c, fields }).is_some() {
            return Err(bad("duplicate aggregate in a LIR payload").with_subcode("PAYLOAD_TAG"));
        }
    }
    if !r.done() {
        return Err(bad(format!(
            "LIR payload has {} trailing byte(s)",
            r.b.len() - r.at
        ))
        .with_subcode("PAYLOAD_CANON"));
    }
    Ok(LirProgram {
        functions,
        exports: Default::default(),
        layouts: Default::default(),
        aggregates,
    })
}

// ---------------------------------------------------------------------------
// The linear validator
// ---------------------------------------------------------------------------

/// Every type that appears in a program, in one place, so the checks below are
/// written once instead of per instruction.
fn walk_types<F>(program: &LirProgram, f: &mut F) -> Result<(), Diagnostic>
where
    F: FnMut(&LirTy) -> Result<(), Diagnostic>,
{
    fn walk<F>(t: &LirTy, f: &mut F) -> Result<(), Diagnostic>
    where
        F: FnMut(&LirTy) -> Result<(), Diagnostic>,
    {
        f(t)?;
        match t {
            LirTy::Ptr { to, .. } => walk(to, f),
            LirTy::Slice { elem, .. } => walk(elem, f),
            LirTy::Arr { elem, .. } => walk(elem, f),
            _ => Ok(()),
        }
    }
    fn slots<F>(v: &[(LirValue, LirTy)], f: &mut F) -> Result<(), Diagnostic>
    where
        F: FnMut(&LirTy) -> Result<(), Diagnostic>,
    {
        for (_, t) in v {
            walk(t, f)?;
        }
        Ok(())
    }
    fn tys<F>(v: &[LirTy], f: &mut F) -> Result<(), Diagnostic>
    where
        F: FnMut(&LirTy) -> Result<(), Diagnostic>,
    {
        for t in v {
            walk(t, f)?;
        }
        Ok(())
    }
    for func in &program.functions {
        slots(&func.params, f)?;
        tys(&func.rets, f)?;
        for (_, _, t) in &func.state_slots {
            walk(t, f)?;
        }
        for r in &func.regions {
            slots(&r.params, f)?;
            for ins in &r.instrs {
                match ins {
                    LirInstr::Const(_, t) => walk(t, f)?,
                    LirInstr::Bin { ty: t, .. }
                    | LirInstr::Tern { ty: t, .. }
                    | LirInstr::Un { ty: t, .. }
                    | LirInstr::Offset { ty: t, .. }
                    | LirInstr::Load { ty: t, .. }
                    | LirInstr::Store { ty: t, .. }
                    | LirInstr::Field { ty: t, .. }
                    | LirInstr::FieldStore { ty: t, .. } => walk(t, f)?,
                    LirInstr::BinK { lit_ty, ty: t, .. } => {
                        walk(lit_ty, f)?;
                        walk(t, f)?;
                    }
                    LirInstr::Cast { from, to, .. } => {
                        walk(from, f)?;
                        walk(to, f)?;
                    }
                    LirInstr::Alloca { ty: t, .. } | LirInstr::Alloc { ty: t, .. } => walk(t, f)?,
                    LirInstr::Update { ty: t, result, .. } => {
                        walk(t, f)?;
                        walk(result, f)?;
                    }
                    LirInstr::MakeSlice { elem, .. } | LirInstr::SliceAt { elem, .. } => {
                        walk(elem, f)?
                    }
                    LirInstr::Construct { ty: t, fields, .. } => {
                        walk(t, f)?;
                        for field in fields {
                            walk(&field.ty, f)?;
                        }
                    }
                    LirInstr::Call { args, rets, .. } => {
                        for (_, t) in args {
                            walk(t, f)?;
                        }
                        tys(rets, f)?;
                    }
                    LirInstr::FnAddr { ty: t, .. } => walk(t, f)?,
                    LirInstr::CallValue { callee, args, rets } => {
                        let _ = callee;
                        for (_, t) in args {
                            walk(t, f)?;
                        }
                        tys(rets, f)?;
                    }
                    LirInstr::FfiCall { params, rets, .. } => {
                        tys(params, f)?;
                        tys(rets, f)?;
                    }
                    LirInstr::CopyArr { ty: t, .. } => walk(t, f)?,
                    LirInstr::Reduce { ty: t, .. } => walk(t, f)?,
                    LirInstr::ValuedParJoin { ty: t, fields, .. } => {
                        if let Some(t) = t {
                            walk(t, f)?;
                        }
                        for field in fields {
                            walk(&field.ty, f)?;
                        }
                    }
                    LirInstr::Copy(_)
                    | LirInstr::Free(_)
                    | LirInstr::Len(_)
                    | LirInstr::Zeroize(_)
                    | LirInstr::Runtime { .. }
                    | LirInstr::FoldBegin { .. }
                    | LirInstr::FoldNext { .. }
                    | LirInstr::ParJoin { .. } => {}
                }
            }
        }
    }
    Ok(())
}

/// The aggregate names the program's types mention.
///
/// A `LirTy::Struct` is a name, a size and an alignment; the payload's aggregate
/// table is what turns that into fields, and an executor cannot take a value apart
/// without an entry. Producing the set here means the producer records every name
/// it can emit and the validator can insist on one entry per name.
pub fn struct_names(program: &LirProgram) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let _ = walk_types(program, &mut |t: &LirTy| {
        if let LirTy::Struct { name, .. } = t {
            names.insert(name.clone());
        }
        Ok(())
    });
    names
}

/// What a `Struct` type claims about an aggregate.
fn check_aggregates(program: &LirProgram) -> Result<(), Diagnostic> {
    let mut check = |t: &LirTy| -> Result<(), Diagnostic> {
        if let LirTy::Struct { name, size, align } = t {
            let Some(agg) = program.aggregates.get(name) else {
                return Err(bad(format!(
                    "aggregate `{name}` is used by a value but absent from the payload table"
                ))
                .with_subcode("PAYLOAD_TYPE"));
            };
            // A zero-sized aggregate has no image and carries no fields; anything
            // else must be laid out to be addressable.
            let mut end = 0u32;
            for (offset, field) in &agg.fields {
                let Some(fsize) = field.size() else {
                    return Err(bad(format!(
                        "aggregate `{name}` has a field with no representation at offset {offset}"
                    ))
                    .with_subcode("PAYLOAD_TYPE"));
                };
                let Some(falign) = field.align() else {
                    return Err(bad(format!(
                        "aggregate `{name}` has an unaligned field at offset {offset}"
                    ))
                    .with_subcode("PAYLOAD_TYPE"));
                };
                if *offset % falign != 0 {
                    return Err(bad(format!(
                        "aggregate `{name}` places a {falign}-aligned field at offset {offset}"
                    ))
                    .with_subcode("PAYLOAD_TYPE"));
                }
                end = end.max(offset.saturating_add(fsize));
            }
            if *size != 0 && end > *size {
                return Err(bad(format!(
                    "aggregate `{name}` is {size} bytes but its fields reach {end}"
                ))
                .with_subcode("PAYLOAD_TYPE"));
            }
            if *align == 0 || !align.is_power_of_two() {
                return Err(bad(format!("aggregate `{name}` has alignment {align}"))
                    .with_subcode("PAYLOAD_TYPE"));
            }
        }
        Ok(())
    };
    walk_types(program, &mut check)
}

fn check_types_sized(program: &LirProgram) -> Result<(), Diagnostic> {
    let mut check =
        |t: &LirTy| -> Result<(), Diagnostic> {
            match t {
                // A pointer to nothing is a raw pointer wearing a type: the payload
                // must not be able to name one.
                LirTy::Ptr { to, .. } => {
                    if to.size().is_none() {
                        return Err(bad("pointer to a type with no representation")
                            .with_subcode("PAYLOAD_TYPE"));
                    }
                    Ok(())
                }
                LirTy::Arr { elem, .. } => {
                    if elem.size().is_none() {
                        return Err(bad("array of a type with no representation")
                            .with_subcode("PAYLOAD_TYPE"));
                    }
                    Ok(())
                }
                LirTy::Int { bits, .. } => {
                    if *bits == 0 || *bits % 8 != 0 {
                        return Err(bad(format!("scalar width {bits} is not a whole byte"))
                            .with_subcode("PAYLOAD_TYPE"));
                    }
                    Ok(())
                }
                LirTy::Slice { elem, .. } => {
                    if elem.size().is_none() {
                        return Err(bad("slice of a type with no representation")
                            .with_subcode("PAYLOAD_TYPE"));
                    }
                    Ok(())
                }
                _ => Ok(()),
            }
        };
    walk_types(program, &mut check)
}

/// SSA and control flow: one definition per value, definition before use, edges
/// that name existing regions, and returns of the declared arity.
fn check_flow(program: &LirProgram) -> Result<(), Diagnostic> {
    for f in &program.functions {
        if f.regions.is_empty() {
            return Err(
                bad(format!("function `{}` has no regions", f.name)).with_subcode("PAYLOAD_FLOW")
            );
        }
        if f.region(f.entry).is_none() {
            return Err(bad(format!(
                "function `{}` enters missing region R{}",
                f.name, f.entry
            ))
            .with_subcode("PAYLOAD_FLOW"));
        }
        let mut defined: BTreeSet<LirValue> = BTreeSet::new();
        let mut define = |v: LirValue, what: &str| -> Result<(), Diagnostic> {
            if !defined.insert(v) {
                return Err(bad(format!(
                    "function `{}` defines value %{v} twice ({what})",
                    f.name
                ))
                .with_subcode("PAYLOAD_FLOW"));
            }
            Ok(())
        };
        for (v, _) in &f.params {
            define(*v, "parameter")?;
        }
        for r in &f.regions {
            for (v, _) in &r.params {
                define(*v, "region parameter")?;
            }
            if r.results.len() != r.instrs.len() {
                return Err(bad(format!(
                    "function `{}` region R{} has {} instruction(s) but {} result slot(s)",
                    f.name,
                    r.id,
                    r.instrs.len(),
                    r.results.len()
                ))
                .with_subcode("PAYLOAD_FLOW"));
            }
            for (index, result) in r.results.iter().enumerate() {
                if let Some(v) = result {
                    define(*v, "instruction result")?;
                }
                // An instruction that defines nothing is a statement, which LIR
                // allows; one that defines a value must have it in `results`,
                // which the arity check above plus `erase` already enforce.
                let _ = index;
            }
        }
        let mut reads = Vec::new();
        for r in &f.regions {
            for (index, ins) in r.instrs.iter().enumerate() {
                reads.clear();
                ins.reads_into(&mut reads);
                for v in &reads {
                    if !defined.contains(v) {
                        return Err(bad(format!(
                            "function `{}` region R{} instruction {index} reads undefined value %{v}",
                            f.name, r.id
                        ))
                        .with_subcode("PAYLOAD_FLOW"));
                    }
                }
            }
            let term_reads = |values: &[LirValue], site: &str| -> Result<(), Diagnostic> {
                for v in values {
                    if !defined.contains(v) {
                        return Err(bad(format!(
                            "function `{}` region R{} {site} reads undefined value %{v}",
                            f.name, r.id
                        ))
                        .with_subcode("PAYLOAD_FLOW"));
                    }
                }
                Ok(())
            };
            let edge = |target: RegionId,
                        args: &[LirValue],
                        site: &str|
             -> Result<(), Diagnostic> {
                let Some(region) = f.region(target) else {
                    return Err(bad(format!(
                        "function `{}` region R{} {site} targets missing region R{target}",
                        f.name, r.id
                    ))
                    .with_subcode("PAYLOAD_FLOW"));
                };
                if region.params.len() != args.len() {
                    return Err(bad(format!(
                        "function `{}` region R{} {site} passes {} value(s) to R{target}, which takes {}",
                        f.name,
                        r.id,
                        args.len(),
                        region.params.len()
                    ))
                    .with_subcode("PAYLOAD_FLOW"));
                }
                term_reads(args, site)
            };
            match &r.term {
                LirTerm::Br {
                    cond,
                    then_args,
                    then_region,
                    else_args,
                    else_region,
                } => {
                    term_reads(std::slice::from_ref(cond), "branch condition")?;
                    edge(*then_region, then_args, "then edge")?;
                    edge(*else_region, else_args, "else edge")?;
                }
                LirTerm::Jmp { target, args } => edge(*target, args, "jump")?,
                LirTerm::Suspend { target, args } => edge(*target, args, "suspend")?,
                LirTerm::Yield {
                    values,
                    target,
                    args,
                } => {
                    term_reads(values, "yield")?;
                    edge(*target, args, "yield edge")?;
                }
                LirTerm::Ret(values, out_params) => {
                    term_reads(values, "return")?;
                    for (index, value) in out_params {
                        if *index as usize >= f.params.len() {
                            return Err(bad(format!(
                                "function `{}` returns parameter {index}, which it does not have",
                                f.name
                            ))
                            .with_subcode("PAYLOAD_FLOW"));
                        }
                        term_reads(std::slice::from_ref(value), "returned parameter")?;
                    }
                    // A generated poll function keeps the original result types
                    // (Ret is Ready); its region returns are the signature.
                    if !f.is_poll && values.len() != f.rets.len() {
                        return Err(bad(format!(
                            "function `{}` region R{} returns {} value(s), the signature declares {}",
                            f.name,
                            r.id,
                            values.len(),
                            f.rets.len()
                        ))
                        .with_subcode("PAYLOAD_FLOW"));
                    }
                }
                LirTerm::PollPending(_) | LirTerm::Unreachable => {}
            }
        }
    }
    Ok(())
}

/// Verify a decoded program against the bytes it came from.
///
/// The order is the order of the argument: the encoding first, because every
/// later check reads the *decoded* program and would be meaningless if the bytes
/// had a second reading.
pub fn verify(bytes: &[u8], program: &LirProgram) -> Result<(), Diagnostic> {
    let reencoded = encode(program)?;
    if reencoded != bytes {
        return Err(bad(format!(
            "LIR payload is not canonical: re-encoding it gives {} byte(s) instead of {}",
            reencoded.len(),
            bytes.len()
        ))
        .with_subcode("PAYLOAD_CANON"));
    }
    check_types_sized(program)?;
    check_aggregates(program)?;
    check_flow(program)?;
    // D-93: a decoded program that calls through a word must name its callees
    // and agree with them, exactly as native requires of a fresh one.
    crate::fnptr::check_agreement(program)?;
    // The definition-before-use pass lives with the erasure that produces the same
    // shape, so both a fresh program and a decoded one answer to one rule.
    crate::erase::validate_program(program).map_err(|d| {
        bad(format!("decoded program does not validate: {}", d.message))
            .with_subcode("PAYLOAD_FLOW")
    })?;
    Ok(())
}
