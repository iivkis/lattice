//! Content addressing: SHA-256, domain separation and the canonical length-
//! prefixed encoding of Core items (SPEC §2.4, §5).
//!
//! The encoding below is the definition of `#H`: a conforming implementation
//! must produce identical bytes. Region order is DFS preorder from the entry
//! region following terminator successor order; values are renumbered by first
//! encounter; local names are never encoded; callee references encode the
//! callee's own canonical hash so mutual recursion needs no index convention.

use crate::core::{
    CallTarget, CoreFn, CoreInstr, CoreRegion, FnKind, LitVal, Op, Terminator, DOMAIN_CANON,
    DOMAIN_WIRE,
};
use crate::surface::{Bound, Mode, Type, TypeArg, TypeKind};
use std::fmt;

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Hash {
    pub hex: String,
}

impl Hash {
    pub fn parse(s: &str) -> Option<Hash> {
        let s = s.trim_start_matches('#');
        if s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) {
            Some(Hash {
                hex: s.to_ascii_lowercase(),
            })
        } else {
            None
        }
    }
    pub fn zero() -> Hash {
        Hash {
            hex: "0".repeat(64),
        }
    }
    pub fn short(&self) -> &str {
        if self.hex.len() >= 12 {
            &self.hex[..12]
        } else {
            &self.hex
        }
    }
    pub fn matches(&self, other: &Hash) -> bool {
        self.hex == other.hex
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.short())
    }
}

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.hex)
    }
}

// ---------------------------------------------------------------------------
// SHA-256 (FIPS 180-4), pure safe Rust, no dependencies.
// ---------------------------------------------------------------------------

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[i * 4..i * 4 + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

/// SHA-256 over `domain ‖ data`, rendered as a `Hash`.
pub fn domain_hash(domain: &[u8], data: &[u8]) -> Hash {
    let mut buf = Vec::with_capacity(domain.len() + data.len());
    buf.extend_from_slice(domain);
    buf.extend_from_slice(data);
    Hash {
        hex: crate::hex::encode(&sha256(&buf)),
    }
}

pub fn hash_bytes(data: &[u8]) -> Hash {
    Hash {
        hex: crate::hex::encode(&sha256(data)),
    }
}

pub fn hash_str(s: &str) -> Hash {
    hash_bytes(s.as_bytes())
}

/// `wire_hash = SHA256(DOMAIN_WIRE ‖ canon_type ‖ step_le)` (§9).
pub fn wire_hash(canon_type: &str, step: u64) -> Hash {
    let mut data = canon_type.as_bytes().to_vec();
    data.extend_from_slice(&step.to_le_bytes());
    domain_hash(DOMAIN_WIRE, &data)
}

// ---------------------------------------------------------------------------
// Canonical encoding
// ---------------------------------------------------------------------------

/// Length-prefixed tuple encoder (§5).
pub struct Encoder {
    buf: Vec<u8>,
}

impl Default for Encoder {
    fn default() -> Self {
        Encoder::new()
    }
}

impl Encoder {
    pub fn new() -> Encoder {
        Encoder { buf: Vec::new() }
    }
    pub fn tag(&mut self, t: u8) {
        self.buf.push(t);
    }
    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }
    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }
    pub fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }
    pub fn i128(&mut self, v: i128) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }
    pub fn f64(&mut self, v: f64) {
        self.buf.extend_from_slice(&v.to_bits().to_be_bytes());
    }
    pub fn bool(&mut self, v: bool) {
        self.buf.push(if v { 1 } else { 0 });
    }
    pub fn str(&mut self, s: &str) {
        self.u64(s.len() as u64);
        self.buf.extend_from_slice(s.as_bytes());
    }
    pub fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.buf.extend_from_slice(b);
    }
    pub fn finish(self) -> Vec<u8> {
        self.buf
    }
    pub fn finish_hash(self) -> Hash {
        domain_hash(DOMAIN_CANON, &self.buf)
    }
}

fn encode_mode(e: &mut Encoder, m: Mode) {
    e.u8(match m {
        Mode::Elided => 0,
        Mode::Own => 1,
        Mode::Borrow => 2,
        Mode::BorrowMut => 3,
    });
}

/// Structural type encoding (§5: constructor tag + encoded parameters; modes and
/// lifetimes included).
pub fn encode_type(e: &mut Encoder, t: &Type) {
    encode_mode(e, t.mode());
    match &t.kind {
        TypeKind::Own(inner) => {
            e.tag(1);
            encode_type(e, inner);
        }
        TypeKind::Borrow {
            lifetime,
            mutable,
            inner,
        } => {
            e.tag(2);
            e.bool(*mutable);
            e.bool(lifetime.is_some());
            if let Some(lt) = lifetime {
                e.str(lt);
            }
            encode_type(e, inner);
        }
        TypeKind::Path { path, args } => {
            e.tag(3);
            e.str(&path.text());
            e.u32(args.len() as u32);
            for a in args {
                match a {
                    TypeArg::Type(t) => {
                        e.tag(1);
                        encode_type(e, t);
                    }
                    TypeArg::Const(x) => {
                        e.tag(2);
                        e.str(&x.span.start.to_string());
                    }
                    TypeArg::Lifetime(l) => {
                        e.tag(3);
                        e.str(l);
                    }
                    TypeArg::Range(_, _) => {
                        e.tag(4);
                    }
                }
            }
        }
        TypeKind::Slice(inner) => {
            e.tag(4);
            encode_type(e, inner);
        }
        TypeKind::Tuple(ts) => {
            e.tag(5);
            e.u32(ts.len() as u32);
            for t in ts {
                encode_type(e, t);
            }
        }
        TypeKind::Unit => e.tag(6),
        TypeKind::Never => e.tag(7),
        TypeKind::Some(bound) => {
            e.tag(8);
            encode_bound(e, bound);
        }
        TypeKind::Any(bound) => {
            e.tag(9);
            encode_bound(e, bound);
        }
    }
}

fn encode_bound(e: &mut Encoder, b: &Bound) {
    e.str(&b.path.text());
    e.u32(b.args.len() as u32);
    for a in &b.args {
        encode_type_arg(e, a);
    }
    match &b.fn_sugar {
        None => e.tag(0),
        Some((args, ret)) => {
            e.tag(1);
            e.u32(args.len() as u32);
            for t in args {
                encode_type(e, t);
            }
            match ret {
                None => e.tag(0),
                Some(t) => {
                    e.tag(1);
                    encode_type(e, t);
                }
            }
        }
    }
}

fn encode_type_arg(e: &mut Encoder, a: &TypeArg) {
    match a {
        TypeArg::Type(t) => {
            e.tag(1);
            encode_type(e, t);
        }
        TypeArg::Const(x) => {
            e.tag(2);
            e.str(&x.span.start.to_string());
        }
        TypeArg::Lifetime(l) => {
            e.tag(3);
            e.str(l);
        }
        TypeArg::Range(_, _) => {
            e.tag(4);
        }
    }
}

fn encode_lit(e: &mut Encoder, l: &LitVal) {
    match l {
        LitVal::Int(i) => {
            e.tag(1);
            e.i128(*i);
        }
        LitVal::Float(f) => {
            e.tag(2);
            e.f64(*f);
        }
        LitVal::Bool(b) => {
            e.tag(3);
            e.bool(*b);
        }
        LitVal::Str(s) => {
            e.tag(4);
            e.str(s);
        }
        LitVal::Bytes(b) => {
            e.tag(5);
            e.bytes(b);
        }
        LitVal::Char(c) => {
            e.tag(6);
            e.u32(*c as u32);
        }
        LitVal::Hash(h) => {
            e.tag(7);
            e.str(h);
        }
        LitVal::Unit => e.tag(8),
        LitVal::Sym(s) => {
            e.tag(9);
            e.str(s);
        }
    }
}

fn encode_op(e: &mut Encoder, op: &Op) {
    // Family tag + parameters; the family tag table is the generated artifact.
    let fam = op.family();
    e.str(fam);
    match op {
        Op::Call { target, nargs } => {
            match target {
                CallTarget::Hash(h) => {
                    e.tag(1);
                    e.str(h);
                }
                CallTarget::Builtin(b) => {
                    e.tag(2);
                    e.str(b);
                }
                CallTarget::Bind(b) => {
                    e.tag(3);
                    e.str(b);
                }
            }
            e.u32(*nargs);
        }
        Op::Grad { target } => match target {
            CallTarget::Hash(h) => {
                e.tag(1);
                e.str(h);
            }
            CallTarget::Builtin(b) => {
                e.tag(2);
                e.str(b);
            }
            CallTarget::Bind(b) => {
                e.tag(3);
                e.str(b);
            }
        },
        _ => {
            // parameter payloads that matter for semantics
            e.str(&format!("{:?}", op));
        }
    }
}

/// Canonical Core function hash (`#H`).
pub fn canonical_fn(f: &CoreFn) -> Hash {
    let mut e = Encoder::new();
    e.tag(0x40); // corefn
    e.str(&f.name);
    e.u8(match f.kind {
        FnKind::Sync => 0,
        FnKind::Async => 1,
        FnKind::Stream => 2,
        FnKind::Chor => 3,
        FnKind::Extern => 4,
    });
    e.u32(f.params.len() as u32);
    for p in &f.params {
        e.str(&p.name);
        encode_type(&mut e, &p.ty);
    }
    e.u32(f.rets.len() as u32);
    for r in &f.rets {
        encode_type(&mut e, r);
    }
    e.u32(f.eff.len() as u32);
    for c in &f.eff {
        e.str(c);
    }
    e.u32(f.cost.len() as u32);
    for (d, t) in &f.cost {
        e.str(d);
        e.str(t);
    }

    // DFS preorder over regions; renumber values on first encounter.
    let mut order: Vec<&CoreRegion> = Vec::new();
    let mut seen: Vec<u32> = Vec::new();
    let mut stack: Vec<u32> = vec![f.entry];
    while let Some(id) = stack.pop() {
        if seen.contains(&id) {
            continue;
        }
        seen.push(id);
        if let Some(r) = f.region(id) {
            order.push(r);
            let mut succ = r.term.successors();
            succ.reverse();
            for s in succ {
                stack.push(s);
            }
        }
    }
    // reachable regions must cover the function in a well-formed CoreFn
    if order.len() != f.regions.len() {
        let mut all: Vec<&CoreRegion> = f.regions.iter().collect();
        all.sort_by_key(|r| r.id);
        for r in all {
            if !seen.contains(&r.id) {
                order.push(r);
            }
        }
    }

    let mut value_ids: Vec<u32> = Vec::new();
    let intern = |v: u32, ids: &mut Vec<u32>| -> u32 {
        if let Some(pos) = ids.iter().position(|x| *x == v) {
            pos as u32
        } else {
            ids.push(v);
            (ids.len() - 1) as u32
        }
    };

    e.u32(order.len() as u32);
    for (i, r) in order.iter().enumerate() {
        e.u32(i as u32); // canonical region index
        e.u32(r.instrs.len() as u32);
        for ins in &r.instrs {
            if let Some(res) = ins.result {
                e.bool(true);
                e.u32(intern(res, &mut value_ids));
            } else {
                e.bool(false);
            }
            encode_op(&mut e, &ins.op);
            e.u32(ins.operands.len() as u32);
            for o in &ins.operands {
                e.u32(intern(*o, &mut value_ids));
            }
            e.u32(ins.lits.len() as u32);
            for l in &ins.lits {
                encode_lit(&mut e, l);
            }
            // The certificate *identity* is part of the hash; a forged cert body
            // is caught by cert_check, not by content addressing. The tag also
            // carries the operational trap bit without changing the encoding of
            // ordinary (non-trapped) Core: 0 = no cert/no trap, 1 = cert/no
            // trap, 2 = no cert/trap, 3 = cert/trap.
            let tag = match (&ins.cert, ins.trap) {
                (None, false) => 0,
                (Some(_), false) => 1,
                (None, true) => 2,
                (Some(_), true) => 3,
            };
            e.u8(tag);
            if let Some(c) = &ins.cert {
                e.str(&c.kind);
                e.str(&c.hash);
            }
        }
        let idx = |id: u32| order.iter().position(|x| x.id == id).unwrap_or(0) as u32;
        match &r.term {
            Terminator::Br {
                cond,
                then_args,
                then_region,
                else_args,
                else_region,
            } => {
                e.tag(1);
                e.u32(intern(*cond, &mut value_ids));
                e.u32(then_args.len() as u32);
                for a in then_args {
                    e.u32(intern(*a, &mut value_ids));
                }
                e.u32(idx(*then_region));
                e.u32(else_args.len() as u32);
                for a in else_args {
                    e.u32(intern(*a, &mut value_ids));
                }
                e.u32(idx(*else_region));
            }
            Terminator::Jmp { target, args } => {
                e.tag(9);
                e.u32(idx(*target));
                e.u32(args.len() as u32);
                for a in args {
                    e.u32(intern(*a, &mut value_ids));
                }
            }
            Terminator::Ret(vs, _) => {
                e.tag(2);
                e.u32(vs.len() as u32);
                for v in vs {
                    e.u32(intern(*v, &mut value_ids));
                }
            }
            Terminator::FoldBrk(r) => {
                e.tag(3);
                e.u32(idx(*r));
            }
            Terminator::ParJoin(r) => {
                e.tag(4);
                e.u32(idx(*r));
            }
            Terminator::Suspend(r, args) => {
                e.tag(5);
                e.u32(idx(*r));
                e.u32(args.len() as u32);
                for v in args {
                    e.u32(intern(*v, &mut value_ids));
                }
            }
            Terminator::Yield(vs, target, args) => {
                e.tag(6);
                e.u32(*target);
                for v in vs {
                    e.u32(intern(*v, &mut value_ids));
                }
                for v in args {
                    e.u32(intern(*v, &mut value_ids));
                }
            }
            Terminator::Stop(vs) => {
                e.tag(7);
                for v in vs {
                    e.u32(intern(*v, &mut value_ids));
                }
            }
            Terminator::Unreachable => e.tag(8),
        }
    }
    e.finish_hash()
}

/// Canonical hash over an arbitrary instruction list (used by the tool layer for
/// skeleton hashing, §8 `E7006`).
pub fn skeleton_hash(instrs: &[CoreInstr]) -> Hash {
    let mut e = Encoder::new();
    e.tag(0x41);
    for i in instrs {
        e.str(i.op.family());
        // Trap and non-trap instructions have different runtime semantics;
        // do not collapse them in the skeleton used by policy checks.
        e.bool(i.trap);
        e.u32(i.operands.len() as u32);
        e.u32(i.lits.len() as u32);
    }
    e.finish_hash()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_known_vectors() {
        assert_eq!(
            crate::hex::encode(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            crate::hex::encode(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            crate::hex::encode(&sha256(b"The quick brown fox jumps over the lazy dog")),
            "d7a8fbb307d7809469ca9abcb0082e4f8d5651e46d3cdb762d02d0bf37c9e592"
        );
    }

    #[test]
    fn hex_roundtrip() {
        let h = hash_str("lattice");
        let bytes = crate::hex::decode(&h.hex).unwrap();
        assert_eq!(crate::hex::encode(&bytes), h.hex);
    }

    #[test]
    fn domain_separation() {
        let a = domain_hash(DOMAIN_CANON, b"x");
        let b = domain_hash(DOMAIN_WIRE, b"x");
        assert_ne!(a, b);
    }

    fn trap_instruction(trap: bool) -> CoreInstr {
        CoreInstr {
            result: Some(0),
            op: Op::Neg {
                ty: crate::core::PrimTy::I64,
            },
            operands: Vec::new(),
            lits: Vec::new(),
            cert: None,
            trap,
            result_ty: None,
            signature: None,
        }
    }

    fn trap_function(trap: bool) -> CoreFn {
        CoreFn {
            hash: Hash::zero(),
            name: "f".into(),
            params: Vec::new(),
            rets: Vec::new(),
            entry: 0,
            regions: vec![CoreRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: vec![trap_instruction(trap)],
                term: Terminator::Ret(vec![0], Vec::new()),
            }],
            kind: FnKind::Sync,
            eff: Vec::new(),
            cost: Vec::new(),
        }
    }

    #[test]
    fn trap_markers_change_canonical_and_skeleton_hashes() {
        assert_ne!(
            canonical_fn(&trap_function(false)),
            canonical_fn(&trap_function(true))
        );
        assert_ne!(
            skeleton_hash(&[trap_instruction(false)]),
            skeleton_hash(&[trap_instruction(true)])
        );
    }
}
