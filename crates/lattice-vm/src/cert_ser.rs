//! Canonical binary encoding of certificate receipts (§11.4, D-96).
//!
//! A `.latb` in LIR form does not carry its Core program, so the reader cannot
//! recompute `erase(core) == lir`. What it carries instead is this bundle: the
//! discharged obligations as *receipts* — the goal that was stated, the
//! derivation tree that discharges it, and the LIR site the discharge belongs
//! to — plus the hash chains that name the declared Core program. The checker
//! (`lattice_vm::container::verify_cert_bundle`) re-checks every derivation
//! rule-by-rule with `check_proof`, verifies that the receipts cover exactly
//! the `*Nocheck` instructions of the payload, and recomputes the envelope's
//! `canonical_hash` from the declared function hashes. It checks properties of
//! the payload; it never re-derives the lowering.
//!
//! The encoding is canonical: decoding and re-encoding a bundle reproduces its
//! bytes, so every value has exactly one spelling and a tampered byte is either
//! undecodable or a different value that the hash chain will not match. Every
//! length is checked against the bytes that remain and recursive types carry a
//! depth bound, so hostile input fails as an error, never as a stack overflow.

use lattice_core::cert_check::{
    ArrCert, ArrRule, AxiomApp, BitCert, BitFact, BitRule, CongCert, CongStep, ConstCert, Farkas,
    LemmaFact, LemmaTable, LiaTree, ProductCert, ProofCert, SepCert, SetCert, SetFact, SetRule,
};
use lattice_core::cost::{CostCert, Monomial, Poly};
use lattice_core::nbe::{Ghost, Value};
use lattice_core::term::{
    Constraint, Goal, Interval, LinExpr, MonoidProp, ProductGoal, Summary, VarRange,
};
use std::collections::BTreeMap;
use std::rc::Rc;

/// Bundle framing: a versioned magic, then the header below.
pub const CERT_MAGIC: &[u8] = b"LATTICE_CERTS=1\n";

/// Recursion bound for nested derivations (`LiaTree`, `Compose`, ghost terms).
/// A bundle nested deeper than this is refused, not crashed on.
const MAX_DEPTH: u32 = 256;

/// One discharged obligation, as the payload's trust step consumes it.
#[derive(Clone, Debug)]
pub struct CertReceipt {
    /// Hash of the (possibly monomorphised) Core function the obligation was
    /// stated in — the `core_hash` the erasure recorded on the LIR function.
    pub core_function: String,
    /// The obligation's id within its function (the `CertRef` id).
    pub obligation: u32,
    /// The obligation kind, spelled as the pipeline spells it for `CertRef`.
    pub kind: String,
    /// The goal that was discharged, summaries included up to the stated prefix.
    pub goal: Goal,
    /// The derivation tree `check_proof` re-verifies.
    pub cert: ProofCert,
    /// `receipt_hash(goal, cert)`: binds the two fields above together.
    pub cert_hash: String,
    /// Index of the LIR function carrying the instruction this receipt justifies.
    pub lir_function: u32,
    /// Id of the LIR region holding that instruction.
    pub lir_region: u32,
    /// Ordinal of the instruction among the region's cert-claiming (`*Nocheck`)
    /// instructions, in program order. An ordinal, not an absolute index, so
    /// later fusion of constant operands cannot move a receipt.
    pub lir_ordinal: u32,
}

/// Everything the no-Core checker needs beside the payload itself.
#[derive(Clone, Debug, Default)]
pub struct CertBundleData {
    /// Hashes of the declared Core program's functions (the template program
    /// the envelope's `canonical_hash` is computed over).
    pub core_functions: Vec<String>,
    /// The provider set `canonical_hash` also names (`provider:<spelling>`).
    pub providers: Vec<String>,
    /// The `core_hash` of every LIR function in the payload, in payload
    /// order — one per function: the erasure provenance the bundle declares
    /// for the program in hand (the payload itself does not carry it).
    pub erased_from: Vec<String>,
    /// Lemma facts `AxiomApp` certificates cite, by name.
    pub lemmas: Vec<LemmaFact>,
    /// One receipt per cert-claiming LIR instruction.
    pub receipts: Vec<CertReceipt>,
}

/// The lemma table a bundle's certificates are re-checked against.
pub fn lemma_table(lemmas: &[LemmaFact]) -> LemmaTable {
    let mut table = LemmaTable::default();
    for lemma in lemmas {
        table.add(lemma.clone());
    }
    table
}

const RECEIPT_DOMAIN: &[u8] = b"LATTICE_CERT_RECEIPT_V1";

/// The binding hash of one receipt: over the canonical encodings of its goal
/// and derivation, so neither can be altered without the mismatch showing.
pub fn receipt_hash(goal: &Goal, cert: &ProofCert) -> Result<String, String> {
    let mut enc = Enc::new();
    enc.goal(goal)?;
    enc.proof_cert(cert, 0)?;
    Ok(lattice_ast::hash::domain_hash(RECEIPT_DOMAIN, &enc.out).hex)
}

/// Encode a bundle. `Err` only when a value exceeds the depth bound.
pub fn encode_bundle(data: &CertBundleData) -> Result<Vec<u8>, String> {
    let mut enc = Enc::new();
    enc.out.extend_from_slice(CERT_MAGIC);
    enc.strings(&data.core_functions)?;
    enc.strings(&data.providers)?;
    enc.strings(&data.erased_from)?;
    enc.uvarint(data.lemmas.len() as u64)?;
    for lemma in &data.lemmas {
        enc.lemma_fact(lemma)?;
    }
    enc.uvarint(data.receipts.len() as u64)?;
    for receipt in &data.receipts {
        enc.receipt(receipt)?;
    }
    Ok(enc.out)
}

/// Decode a bundle, rejecting any trailing or truncated byte.
pub fn decode_bundle(bytes: &[u8]) -> Result<CertBundleData, String> {
    let mut dec = Dec::new(bytes);
    if dec.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err("certificate bundle has the wrong magic".into());
    }
    let core_functions = dec.strings()?;
    let providers = dec.strings()?;
    let erased_from = dec.strings()?;
    let nlemmas = dec.count()?;
    let mut lemmas = Vec::with_capacity(nlemmas);
    for _ in 0..nlemmas {
        lemmas.push(dec.lemma_fact()?);
    }
    let nreceipts = dec.count()?;
    let mut receipts = Vec::with_capacity(nreceipts);
    for _ in 0..nreceipts {
        receipts.push(dec.receipt()?);
    }
    dec.finish()?;
    Ok(CertBundleData {
        core_functions,
        providers,
        erased_from,
        lemmas,
        receipts,
    })
}

// ---------------------------------------------------------------------------
// Writer
// ---------------------------------------------------------------------------

struct Enc {
    out: Vec<u8>,
}

impl Enc {
    fn new() -> Enc {
        Enc { out: Vec::new() }
    }

    fn byte(&mut self, b: u8) {
        self.out.push(b);
    }

    fn raw(&mut self, b: &[u8]) {
        self.out.extend_from_slice(b);
    }

    fn uvarint(&mut self, mut v: u64) -> Result<(), String> {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.byte(b);
                return Ok(());
            }
            self.byte(b | 0x80);
        }
    }

    fn u128v(&mut self, mut v: u128) -> Result<(), String> {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.byte(b);
                return Ok(());
            }
            self.byte(b | 0x80);
        }
    }

    fn i128(&mut self, v: i128) -> Result<(), String> {
        // Zigzag: small magnitudes stay short.
        let zz = ((v << 1) ^ (v >> 127)) as u128;
        self.u128v(zz)
    }

    fn boolean(&mut self, b: bool) {
        self.byte(u8::from(b));
    }

    fn text(&mut self, s: &str) -> Result<(), String> {
        self.uvarint(s.len() as u64)?;
        self.raw(s.as_bytes());
        Ok(())
    }

    fn strings(&mut self, ss: &[String]) -> Result<(), String> {
        self.uvarint(ss.len() as u64)?;
        for s in ss {
            self.text(s)?;
        }
        Ok(())
    }

    fn opt_i128(&mut self, o: Option<i128>) -> Result<(), String> {
        match o {
            None => self.boolean(false),
            Some(v) => {
                self.boolean(true);
                return self.i128(v);
            }
        }
        Ok(())
    }

    fn pair_i128(&mut self, p: &(i128, i128)) -> Result<(), String> {
        self.i128(p.0)?;
        self.i128(p.1)
    }

    fn fraction(&mut self, f: &lattice_core::term::Fraction) -> Result<(), String> {
        self.i128(f.num)?;
        self.i128(f.den)
    }

    fn lin_expr(&mut self, e: &LinExpr) -> Result<(), String> {
        self.uvarint(e.coeffs.len() as u64)?;
        for (var, coef) in &e.coeffs {
            self.text(var)?;
            self.i128(*coef)?;
        }
        self.i128(e.constant)
    }

    fn constraint(&mut self, c: &Constraint) -> Result<(), String> {
        self.lin_expr(&c.expr)?;
        self.text(&c.origin)
    }

    fn var_range(&mut self, r: &VarRange) -> Result<(), String> {
        self.opt_i128(r.lo)?;
        self.opt_i128(r.hi)?;
        self.boolean(r.integer);
        Ok(())
    }

    fn interval(&mut self, i: &Interval) -> Result<(), String> {
        self.opt_i128(i.lo)?;
        self.opt_i128(i.hi)
    }

    fn monoid_prop(&mut self, m: &MonoidProp) -> Result<(), String> {
        match m {
            MonoidProp::Associative { op } => {
                self.byte(0);
                self.text(op)
            }
            MonoidProp::Identity { op, identity } => {
                self.byte(1);
                self.text(op)?;
                self.text(identity)
            }
            MonoidProp::Commutative { op } => {
                self.byte(2);
                self.text(op)
            }
        }
    }

    fn monomial(&mut self, m: &Monomial) -> Result<(), String> {
        self.uvarint(m.0.len() as u64)?;
        for (var, exp) in &m.0 {
            self.text(var)?;
            self.uvarint(u64::from(*exp))?;
        }
        Ok(())
    }

    fn poly(&mut self, p: &Poly) -> Result<(), String> {
        self.uvarint(p.terms.len() as u64)?;
        for (mono, coef) in &p.terms {
            self.monomial(mono)?;
            self.i128(*coef)?;
        }
        Ok(())
    }

    fn product_goal(&mut self, g: &ProductGoal) -> Result<(), String> {
        self.poly(&g.product)?;
        self.uvarint(g.factors.len() as u64)?;
        for f in &g.factors {
            self.lin_expr(f)?;
        }
        self.i128(g.target)
    }

    fn summary(&mut self, s: &Summary) -> Result<(), String> {
        self.lin_expr(&s.fact)?;
        self.uvarint(s.premises.len() as u64)?;
        for p in &s.premises {
            self.lin_expr(p)?;
        }
        self.uvarint(s.support.len() as u64)?;
        for i in &s.support {
            self.uvarint(*i as u64)?;
        }
        self.proof_cert(&s.derivation, 1)
    }

    fn goal(&mut self, g: &Goal) -> Result<(), String> {
        self.uvarint(g.hypotheses.len() as u64)?;
        for h in &g.hypotheses {
            self.constraint(h)?;
        }
        self.constraint(&g.conclusion)?;
        self.uvarint(g.ranges.len() as u64)?;
        for (name, range) in &g.ranges {
            self.text(name)?;
            self.var_range(range)?;
        }
        self.text(&g.statement)?;
        match &g.monoid {
            None => self.boolean(false),
            Some(m) => {
                self.boolean(true);
                self.monoid_prop(m)?;
            }
        }
        match &g.product {
            None => self.boolean(false),
            Some(p) => {
                self.boolean(true);
                self.product_goal(p)?;
            }
        }
        // Only the citable prefix travels: entries past `summary_len` belong
        // to later program points and the checker must not see them either.
        let visible = g.visible_summaries();
        self.uvarint(visible as u64)?;
        for i in 0..visible {
            let s = g
                .summary(i)
                .ok_or_else(|| "goal cites a summary past its pool".to_string())?;
            self.summary(&s)?;
        }
        self.uvarint(g.summary_roots.len() as u64)?;
        for r in &g.summary_roots {
            self.uvarint(*r as u64)?;
        }
        Ok(())
    }

    fn farkas(&mut self, f: &Farkas) -> Result<(), String> {
        self.uvarint(f.weights.len() as u64)?;
        for w in &f.weights {
            self.fraction(w)?;
        }
        self.fraction(&f.goal_weight)
    }

    fn lia_tree(&mut self, t: &LiaTree, depth: u32) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        match t {
            LiaTree::Leaf(f) => {
                self.byte(0);
                self.farkas(f)
            }
            LiaTree::Branch {
                var,
                pivot,
                then_tree,
                else_tree,
            } => {
                self.byte(1);
                self.text(var)?;
                self.i128(*pivot)?;
                self.lia_tree(then_tree, depth + 1)?;
                self.lia_tree(else_tree, depth + 1)
            }
        }
    }

    fn bit_rule(&mut self, r: &BitRule) -> Result<(), String> {
        match r {
            BitRule::VarRange => self.byte(0),
            BitRule::Constant(v) => {
                self.byte(1);
                self.i128(*v)?;
            }
            BitRule::Shl { src, amount } => {
                self.byte(2);
                self.text(src)?;
                self.uvarint(u64::from(*amount))?;
            }
            BitRule::Add { a, b } => {
                self.byte(3);
                self.text(a)?;
                self.text(b)?;
            }
            BitRule::Sub { a, b } => {
                self.byte(4);
                self.text(a)?;
                self.text(b)?;
            }
            BitRule::AndMask { src, bits } => {
                self.byte(5);
                self.text(src)?;
                self.uvarint(u64::from(*bits))?;
            }
            BitRule::Truncate { src, bits } => {
                self.byte(6);
                self.text(src)?;
                self.uvarint(u64::from(*bits))?;
            }
            BitRule::MidHalf { a, b } => {
                self.byte(7);
                self.text(a)?;
                self.text(b)?;
            }
            BitRule::BitLen { src } => {
                self.byte(8);
                self.text(src)?;
            }
            BitRule::Popcnt { src } => {
                self.byte(9);
                self.text(src)?;
            }
        }
        Ok(())
    }

    fn proof_cert(&mut self, c: &ProofCert, depth: u32) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        match c {
            ProofCert::FarkasLia(t) => {
                self.byte(0);
                self.lia_tree(t, depth)
            }
            ProofCert::BitInterval(c) => {
                self.byte(1);
                self.uvarint(c.facts.len() as u64)?;
                for f in &c.facts {
                    self.text(&f.target)?;
                    self.interval(&f.interval)?;
                    self.bit_rule(&f.rule)?;
                }
                Ok(())
            }
            ProofCert::SetNorm(c) => {
                self.byte(2);
                self.uvarint(c.facts.len() as u64)?;
                for f in &c.facts {
                    self.set_fact(f)?;
                }
                Ok(())
            }
            ProofCert::ArrFrame(c) => {
                self.byte(3);
                self.arr_cert(c)
            }
            ProofCert::SepInterval(c) => {
                self.byte(4);
                self.uvarint(c.pieces.len() as u64)?;
                for p in &c.pieces {
                    self.pair_i128(p)?;
                }
                match &c.total {
                    None => self.boolean(false),
                    Some(p) => {
                        self.boolean(true);
                        self.pair_i128(p)?;
                    }
                }
                Ok(())
            }
            ProofCert::CongChain(c) => {
                self.byte(5);
                self.uvarint(c.steps.len() as u64)?;
                for s in &c.steps {
                    self.cong_step(s)?;
                }
                self.lin_expr(&c.conclusion)
            }
            ProofCert::CongProduct(c) => {
                self.byte(6);
                self.product_cert(c, depth)
            }
            ProofCert::CostMonotone(c) => {
                self.byte(7);
                self.cost_cert(c)
            }
            ProofCert::ConstEval(c) => {
                self.byte(8);
                self.const_cert(c, depth)
            }
            ProofCert::AxiomApp(a) => {
                self.byte(9);
                self.axiom_app(a)
            }
            ProofCert::Compose(parts) => {
                self.byte(10);
                self.uvarint(parts.len() as u64)?;
                for p in parts {
                    self.proof_cert(p, depth + 1)?;
                }
                Ok(())
            }
        }
    }

    fn set_fact(&mut self, f: &SetFact) -> Result<(), String> {
        self.text(&f.target)?;
        self.uvarint(f.pieces.len() as u64)?;
        for p in &f.pieces {
            self.pair_i128(p)?;
        }
        match &f.rule {
            SetRule::Singleton(v) => {
                self.byte(0);
                self.i128(*v)?;
            }
            SetRule::Interval(lo, hi) => {
                self.byte(1);
                self.i128(*lo)?;
                self.i128(*hi)?;
            }
            SetRule::Union(a, b) => {
                self.byte(2);
                self.uvarint(*a as u64)?;
                self.uvarint(*b as u64)?;
            }
            SetRule::Intersect(a, b) => {
                self.byte(3);
                self.uvarint(*a as u64)?;
                self.uvarint(*b as u64)?;
            }
            SetRule::Difference(a, b) => {
                self.byte(4);
                self.uvarint(*a as u64)?;
                self.uvarint(*b as u64)?;
            }
            SetRule::FinRange(n) => {
                self.byte(5);
                self.i128(*n)?;
            }
        }
        Ok(())
    }

    fn arr_rule(&mut self, r: &ArrRule) -> Result<(), String> {
        match r {
            ArrRule::Write { index, value } => {
                self.byte(0);
                self.i128(*index)?;
                self.i128(*value)?;
            }
            ArrRule::Frame { lo, hi } => {
                self.byte(1);
                self.i128(*lo)?;
                self.i128(*hi)?;
            }
        }
        Ok(())
    }

    fn arr_cert(&mut self, c: &ArrCert) -> Result<(), String> {
        self.uvarint(c.steps.len() as u64)?;
        for s in &c.steps {
            self.arr_rule(s)?;
        }
        self.i128(c.read_index)?;
        self.i128(c.expected)
    }

    fn cong_step(&mut self, s: &CongStep) -> Result<(), String> {
        match s {
            CongStep::Hypothesis(i) => {
                self.byte(0);
                self.uvarint(*i as u64)?;
            }
            CongStep::Symmetry(i) => {
                self.byte(1);
                self.uvarint(*i as u64)?;
            }
            CongStep::Transitivity(a, b) => {
                self.byte(2);
                self.uvarint(*a as u64)?;
                self.uvarint(*b as u64)?;
            }
            CongStep::Refl(e) => {
                self.byte(3);
                self.lin_expr(e)?;
            }
        }
        Ok(())
    }

    fn product_cert(&mut self, c: &ProductCert, depth: u32) -> Result<(), String> {
        self.uvarint(c.factors.len() as u64)?;
        for f in &c.factors {
            self.lin_expr(f)?;
        }
        self.uvarint(c.bounds.len() as u64)?;
        for b in &c.bounds {
            self.i128(*b)?;
        }
        self.uvarint(c.proofs.len() as u64)?;
        for p in &c.proofs {
            self.proof_cert(p, depth + 1)?;
        }
        Ok(())
    }

    fn cost_cert(&mut self, c: &CostCert) -> Result<(), String> {
        self.text(&c.dimension)?;
        self.uvarint(c.difference.len() as u64)?;
        for (mono, coef) in &c.difference {
            self.monomial(mono)?;
            self.i128(*coef)?;
        }
        self.strings(&c.nonneg_vars)
    }

    fn ghost(&mut self, g: &Ghost, depth: u32) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        match g {
            Ghost::Int(v) => {
                self.byte(0);
                self.i128(*v)?;
            }
            Ghost::Bool(b) => {
                self.byte(1);
                self.boolean(*b);
            }
            Ghost::Var(s) => {
                self.byte(2);
                self.text(s)?;
            }
            Ghost::Neg(a) => {
                self.byte(3);
                self.ghost(a, depth + 1)?;
            }
            Ghost::Add(a, b) => self.ghost_pair(4, a, b, depth)?,
            Ghost::Sub(a, b) => self.ghost_pair(5, a, b, depth)?,
            Ghost::Mul(a, b) => self.ghost_pair(6, a, b, depth)?,
            Ghost::Div(a, b) => self.ghost_pair(7, a, b, depth)?,
            Ghost::Rem(a, b) => self.ghost_pair(8, a, b, depth)?,
            Ghost::Eq(a, b) => self.ghost_pair(9, a, b, depth)?,
            Ghost::Lt(a, b) => self.ghost_pair(10, a, b, depth)?,
            Ghost::Le(a, b) => self.ghost_pair(11, a, b, depth)?,
            Ghost::And(a, b) => self.ghost_pair(12, a, b, depth)?,
            Ghost::Or(a, b) => self.ghost_pair(13, a, b, depth)?,
            Ghost::Not(a) => {
                self.byte(14);
                self.ghost(a, depth + 1)?;
            }
            Ghost::If(c, t, e) => {
                self.byte(15);
                self.ghost(c, depth + 1)?;
                self.ghost(t, depth + 1)?;
                self.ghost(e, depth + 1)?;
            }
            Ghost::BitLen(a) => {
                self.byte(16);
                self.ghost(a, depth + 1)?;
            }
            Ghost::Pow2(a) => {
                self.byte(17);
                self.ghost(a, depth + 1)?;
            }
            Ghost::SizeOf(s) => {
                self.byte(18);
                self.text(s)?;
            }
            Ghost::AlignOf(s) => {
                self.byte(19);
                self.text(s)?;
            }
            Ghost::OffsetOf(a, b) => {
                self.byte(20);
                self.text(a)?;
                self.text(b)?;
            }
            Ghost::LenOf(s) => {
                self.byte(21);
                self.text(s)?;
            }
        }
        Ok(())
    }

    fn ghost_pair(&mut self, tag: u8, a: &Ghost, b: &Ghost, depth: u32) -> Result<(), String> {
        self.byte(tag);
        self.ghost(a, depth + 1)?;
        self.ghost(b, depth + 1)
    }

    fn value(&mut self, v: &Value, depth: u32) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        match v {
            Value::Int(x) => {
                self.byte(0);
                self.i128(*x)?;
            }
            Value::Bool(b) => {
                self.byte(1);
                self.boolean(*b);
            }
            Value::Unit => self.byte(2),
            Value::Struct(fields) => {
                self.byte(3);
                self.uvarint(fields.len() as u64)?;
                for (name, fv) in fields {
                    self.text(name)?;
                    self.value(fv, depth + 1)?;
                }
            }
            Value::Enum(name, args) => {
                self.byte(4);
                self.text(name)?;
                self.uvarint(args.len() as u64)?;
                for a in args {
                    self.value(a, depth + 1)?;
                }
            }
            Value::Array(items) => {
                self.byte(5);
                self.uvarint(items.len() as u64)?;
                for a in items {
                    self.value(a, depth + 1)?;
                }
            }
            Value::Str(s) => {
                self.byte(6);
                self.text(s)?;
            }
        }
        Ok(())
    }

    fn const_cert(&mut self, c: &ConstCert, depth: u32) -> Result<(), String> {
        self.ghost(&c.expr, depth + 1)?;
        self.value(&c.value, depth + 1)?;
        self.uvarint(c.fuel)
    }

    fn axiom_app(&mut self, a: &AxiomApp) -> Result<(), String> {
        self.text(&a.lemma)?;
        self.uvarint(a.args.len() as u64)?;
        for v in &a.args {
            self.i128(*v)?;
        }
        self.uvarint(a.clause as u64)?;
        match &a.monoid {
            None => self.boolean(false),
            Some(m) => {
                self.boolean(true);
                self.monoid_prop(m)?;
            }
        }
        Ok(())
    }

    fn lemma_fact(&mut self, l: &LemmaFact) -> Result<(), String> {
        self.text(&l.name)?;
        self.strings(&l.params)?;
        self.uvarint(l.requires.len() as u64)?;
        for e in &l.requires {
            self.lin_expr(e)?;
        }
        self.uvarint(l.ensures.len() as u64)?;
        for e in &l.ensures {
            self.lin_expr(e)?;
        }
        self.uvarint(l.monoid_ensures.len() as u64)?;
        for m in &l.monoid_ensures {
            self.monoid_prop(m)?;
        }
        Ok(())
    }

    fn receipt(&mut self, r: &CertReceipt) -> Result<(), String> {
        self.text(&r.core_function)?;
        self.uvarint(u64::from(r.obligation))?;
        self.text(&r.kind)?;
        self.goal(&r.goal)?;
        self.proof_cert(&r.cert, 0)?;
        self.text(&r.cert_hash)?;
        self.uvarint(u64::from(r.lir_function))?;
        self.uvarint(u64::from(r.lir_region))?;
        self.uvarint(u64::from(r.lir_ordinal))
    }
}

// ---------------------------------------------------------------------------
// Reader
// ---------------------------------------------------------------------------

struct Dec<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> Dec<'a> {
    fn new(b: &'a [u8]) -> Dec<'a> {
        Dec { b, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.b.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.remaining() < n {
            return Err("truncated certificate bundle".into());
        }
        let s = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn byte(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn uvarint(&mut self) -> Result<u64, String> {
        let mut v: u64 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            if shift >= 64 {
                return Err("varint too long".into());
            }
            v |= u64::from(b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                return Ok(v);
            }
        }
    }

    fn u128v(&mut self) -> Result<u128, String> {
        let mut v: u128 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            if shift >= 128 {
                return Err("varint too long".into());
            }
            v |= u128::from(b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                return Ok(v);
            }
        }
    }

    fn i128(&mut self) -> Result<i128, String> {
        let v = self.u128v()?;
        Ok(((v >> 1) as i128) ^ -((v & 1) as i128))
    }

    fn boolean(&mut self) -> Result<bool, String> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(format!("invalid boolean byte {other}")),
        }
    }

    /// A collection length, bounded by the bytes left: every element below
    /// encodes to at least one byte, so a larger claim cannot be satisfied.
    fn count(&mut self) -> Result<usize, String> {
        let n = self.uvarint()?;
        if n > self.remaining() as u64 {
            return Err("collection length runs past the bundle".into());
        }
        Ok(n as usize)
    }

    fn text(&mut self) -> Result<String, String> {
        let n = self.count()?;
        let b = self.take(n)?;
        std::str::from_utf8(b)
            .map(|s| s.to_string())
            .map_err(|_| "certificate bundle is not valid UTF-8".to_string())
    }

    fn strings(&mut self) -> Result<Vec<String>, String> {
        let n = self.count()?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.text()?);
        }
        Ok(out)
    }

    fn finish(&mut self) -> Result<(), String> {
        if self.pos != self.b.len() {
            return Err("trailing bytes after the certificate bundle".into());
        }
        Ok(())
    }

    fn opt_i128(&mut self) -> Result<Option<i128>, String> {
        if self.boolean()? {
            Ok(Some(self.i128()?))
        } else {
            Ok(None)
        }
    }

    fn pair_i128(&mut self) -> Result<(i128, i128), String> {
        Ok((self.i128()?, self.i128()?))
    }

    fn fraction(&mut self) -> Result<lattice_core::term::Fraction, String> {
        Ok(lattice_core::term::Fraction {
            num: self.i128()?,
            den: self.i128()?,
        })
    }

    fn lin_expr(&mut self) -> Result<LinExpr, String> {
        let n = self.count()?;
        let mut coeffs = BTreeMap::new();
        for _ in 0..n {
            let var = self.text()?;
            let coef = self.i128()?;
            if coeffs.insert(var, coef).is_some() {
                // A duplicate variable cannot be the encoding of a map.
                return Err("linear expression repeats a variable".into());
            }
        }
        Ok(LinExpr {
            coeffs,
            constant: self.i128()?,
        })
    }

    fn constraint(&mut self) -> Result<Constraint, String> {
        Ok(Constraint {
            expr: self.lin_expr()?,
            origin: self.text()?,
        })
    }

    fn var_range(&mut self) -> Result<VarRange, String> {
        Ok(VarRange {
            lo: self.opt_i128()?,
            hi: self.opt_i128()?,
            integer: self.boolean()?,
        })
    }

    fn interval(&mut self) -> Result<Interval, String> {
        Ok(Interval {
            lo: self.opt_i128()?,
            hi: self.opt_i128()?,
        })
    }

    fn monoid_prop(&mut self) -> Result<MonoidProp, String> {
        Ok(match self.byte()? {
            0 => MonoidProp::Associative { op: self.text()? },
            1 => {
                let op = self.text()?;
                let identity = self.text()?;
                MonoidProp::Identity { op, identity }
            }
            2 => MonoidProp::Commutative { op: self.text()? },
            other => return Err(format!("unknown monoid law tag {other}")),
        })
    }

    fn monomial(&mut self) -> Result<Monomial, String> {
        let n = self.count()?;
        let mut map = BTreeMap::new();
        for _ in 0..n {
            let var = self.text()?;
            let exp = self.uvarint()?;
            let exp =
                u32::try_from(exp).map_err(|_| "monomial exponent overflows u32".to_string())?;
            if map.insert(var, exp).is_some() {
                return Err("monomial repeats a variable".into());
            }
        }
        Ok(Monomial(map))
    }

    fn poly(&mut self) -> Result<Poly, String> {
        let n = self.count()?;
        let mut terms = BTreeMap::new();
        for _ in 0..n {
            let mono = self.monomial()?;
            let coef = self.i128()?;
            if terms.insert(mono, coef).is_some() {
                return Err("polynomial repeats a monomial".into());
            }
        }
        Ok(Poly { terms })
    }

    fn product_goal(&mut self) -> Result<ProductGoal, String> {
        let product = self.poly()?;
        let n = self.count()?;
        let mut factors = Vec::with_capacity(n);
        for _ in 0..n {
            factors.push(self.lin_expr()?);
        }
        Ok(ProductGoal {
            product,
            factors,
            target: self.i128()?,
        })
    }

    fn summary(&mut self) -> Result<Summary, String> {
        let fact = self.lin_expr()?;
        let n = self.count()?;
        let mut premises = Vec::with_capacity(n);
        for _ in 0..n {
            premises.push(self.lin_expr()?);
        }
        let n = self.count()?;
        let mut support = Vec::with_capacity(n);
        for _ in 0..n {
            support.push(self.uvarint()? as usize);
        }
        Ok(Summary {
            fact,
            premises,
            support,
            derivation: self.proof_cert(1)?,
        })
    }

    fn goal(&mut self) -> Result<Goal, String> {
        let n = self.count()?;
        let mut hypotheses = Vec::with_capacity(n);
        for _ in 0..n {
            hypotheses.push(self.constraint()?);
        }
        let conclusion = self.constraint()?;
        let nranges = self.count()?;
        let mut ranges = BTreeMap::new();
        for _ in 0..nranges {
            let name = self.text()?;
            let range = self.var_range()?;
            if ranges.insert(name, range).is_some() {
                return Err("goal repeats a range variable".into());
            }
        }
        let statement = self.text()?;
        let monoid = if self.boolean()? {
            Some(self.monoid_prop()?)
        } else {
            None
        };
        let product = if self.boolean()? {
            Some(self.product_goal()?)
        } else {
            None
        };
        let nsummaries = self.count()?;
        let pool = lattice_core::term::SummaryPool::new();
        for _ in 0..nsummaries {
            pool.push(Rc::new(self.summary()?));
        }
        let nroots = self.count()?;
        let mut summary_roots = Vec::with_capacity(nroots);
        for _ in 0..nroots {
            summary_roots.push(self.uvarint()? as usize);
        }
        Ok(Goal {
            hypotheses,
            conclusion,
            ranges,
            statement,
            monoid,
            product,
            summaries: Rc::new(pool),
            summary_len: nsummaries,
            summary_roots,
        })
    }

    fn farkas(&mut self) -> Result<Farkas, String> {
        let n = self.count()?;
        let mut weights = Vec::with_capacity(n);
        for _ in 0..n {
            weights.push(self.fraction()?);
        }
        Ok(Farkas {
            weights,
            goal_weight: self.fraction()?,
        })
    }

    fn lia_tree(&mut self, depth: u32) -> Result<LiaTree, String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        Ok(match self.byte()? {
            0 => LiaTree::Leaf(self.farkas()?),
            1 => {
                let var = self.text()?;
                let pivot = self.i128()?;
                let then_tree = Box::new(self.lia_tree(depth + 1)?);
                let else_tree = Box::new(self.lia_tree(depth + 1)?);
                LiaTree::Branch {
                    var,
                    pivot,
                    then_tree,
                    else_tree,
                }
            }
            other => return Err(format!("unknown lia tree tag {other}")),
        })
    }

    fn bit_rule(&mut self) -> Result<BitRule, String> {
        Ok(match self.byte()? {
            0 => BitRule::VarRange,
            1 => BitRule::Constant(self.i128()?),
            2 => {
                let src = self.text()?;
                let amount = self.u32()?;
                BitRule::Shl { src, amount }
            }
            3 => {
                let a = self.text()?;
                let b = self.text()?;
                BitRule::Add { a, b }
            }
            4 => {
                let a = self.text()?;
                let b = self.text()?;
                BitRule::Sub { a, b }
            }
            5 => {
                let src = self.text()?;
                let bits = self.u32()?;
                BitRule::AndMask { src, bits }
            }
            6 => {
                let src = self.text()?;
                let bits = self.u32()?;
                BitRule::Truncate { src, bits }
            }
            7 => {
                let a = self.text()?;
                let b = self.text()?;
                BitRule::MidHalf { a, b }
            }
            8 => BitRule::BitLen { src: self.text()? },
            9 => BitRule::Popcnt { src: self.text()? },
            other => return Err(format!("unknown bit rule tag {other}")),
        })
    }

    fn u32(&mut self) -> Result<u32, String> {
        u32::try_from(self.uvarint()?).map_err(|_| "value overflows u32".to_string())
    }

    fn proof_cert(&mut self, depth: u32) -> Result<ProofCert, String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        Ok(match self.byte()? {
            0 => ProofCert::FarkasLia(self.lia_tree(depth)?),
            1 => {
                let n = self.count()?;
                let mut facts = Vec::with_capacity(n);
                for _ in 0..n {
                    facts.push(BitFact {
                        target: self.text()?,
                        interval: self.interval()?,
                        rule: self.bit_rule()?,
                    });
                }
                ProofCert::BitInterval(BitCert { facts })
            }
            2 => {
                let n = self.count()?;
                let mut facts = Vec::with_capacity(n);
                for _ in 0..n {
                    facts.push(SetFact {
                        target: self.text()?,
                        pieces: self.pairs()?,
                        rule: self.set_rule()?,
                    });
                }
                ProofCert::SetNorm(SetCert { facts })
            }
            3 => ProofCert::ArrFrame(self.arr_cert()?),
            4 => {
                let pieces = self.pairs()?;
                let total = if self.boolean()? {
                    Some(self.pair_i128()?)
                } else {
                    None
                };
                ProofCert::SepInterval(SepCert { pieces, total })
            }
            5 => {
                let n = self.count()?;
                let mut steps = Vec::with_capacity(n);
                for _ in 0..n {
                    steps.push(self.cong_step()?);
                }
                ProofCert::CongChain(CongCert {
                    steps,
                    conclusion: self.lin_expr()?,
                })
            }
            6 => ProofCert::CongProduct(self.product_cert(depth)?),
            7 => ProofCert::CostMonotone(self.cost_cert()?),
            8 => ProofCert::ConstEval(self.const_cert(depth)?),
            9 => ProofCert::AxiomApp(self.axiom_app()?),
            10 => {
                let n = self.count()?;
                let mut parts = Vec::with_capacity(n);
                for _ in 0..n {
                    parts.push(self.proof_cert(depth + 1)?);
                }
                ProofCert::Compose(parts)
            }
            other => return Err(format!("unknown certificate tag {other}")),
        })
    }

    fn pairs(&mut self) -> Result<Vec<(i128, i128)>, String> {
        let n = self.count()?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.pair_i128()?);
        }
        Ok(out)
    }

    fn set_rule(&mut self) -> Result<SetRule, String> {
        Ok(match self.byte()? {
            0 => SetRule::Singleton(self.i128()?),
            1 => {
                let lo = self.i128()?;
                let hi = self.i128()?;
                SetRule::Interval(lo, hi)
            }
            2 => {
                let a = self.usize()?;
                let b = self.usize()?;
                SetRule::Union(a, b)
            }
            3 => {
                let a = self.usize()?;
                let b = self.usize()?;
                SetRule::Intersect(a, b)
            }
            4 => {
                let a = self.usize()?;
                let b = self.usize()?;
                SetRule::Difference(a, b)
            }
            5 => SetRule::FinRange(self.i128()?),
            other => return Err(format!("unknown set rule tag {other}")),
        })
    }

    fn usize(&mut self) -> Result<usize, String> {
        usize::try_from(self.uvarint()?).map_err(|_| "value overflows usize".to_string())
    }

    fn arr_rule(&mut self) -> Result<ArrRule, String> {
        Ok(match self.byte()? {
            0 => {
                let index = self.i128()?;
                let value = self.i128()?;
                ArrRule::Write { index, value }
            }
            1 => {
                let lo = self.i128()?;
                let hi = self.i128()?;
                ArrRule::Frame { lo, hi }
            }
            other => return Err(format!("unknown array rule tag {other}")),
        })
    }

    fn arr_cert(&mut self) -> Result<ArrCert, String> {
        let n = self.count()?;
        let mut steps = Vec::with_capacity(n);
        for _ in 0..n {
            steps.push(self.arr_rule()?);
        }
        Ok(ArrCert {
            steps,
            read_index: self.i128()?,
            expected: self.i128()?,
        })
    }

    fn cong_step(&mut self) -> Result<CongStep, String> {
        Ok(match self.byte()? {
            0 => CongStep::Hypothesis(self.usize()?),
            1 => CongStep::Symmetry(self.usize()?),
            2 => {
                let a = self.usize()?;
                let b = self.usize()?;
                CongStep::Transitivity(a, b)
            }
            3 => CongStep::Refl(self.lin_expr()?),
            other => return Err(format!("unknown congruence step tag {other}")),
        })
    }

    fn product_cert(&mut self, depth: u32) -> Result<ProductCert, String> {
        let n = self.count()?;
        let mut factors = Vec::with_capacity(n);
        for _ in 0..n {
            factors.push(self.lin_expr()?);
        }
        let n = self.count()?;
        let mut bounds = Vec::with_capacity(n);
        for _ in 0..n {
            bounds.push(self.i128()?);
        }
        let n = self.count()?;
        let mut proofs = Vec::with_capacity(n);
        for _ in 0..n {
            proofs.push(self.proof_cert(depth + 1)?);
        }
        Ok(ProductCert {
            factors,
            bounds,
            proofs,
        })
    }

    fn cost_cert(&mut self) -> Result<CostCert, String> {
        let dimension = self.text()?;
        let n = self.count()?;
        let mut difference = Vec::with_capacity(n);
        for _ in 0..n {
            let mono = self.monomial()?;
            let coef = self.i128()?;
            difference.push((mono, coef));
        }
        Ok(CostCert {
            dimension,
            difference,
            nonneg_vars: self.strings()?,
        })
    }

    fn ghost(&mut self, depth: u32) -> Result<Ghost, String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        Ok(match self.byte()? {
            0 => Ghost::Int(self.i128()?),
            1 => Ghost::Bool(self.boolean()?),
            2 => Ghost::Var(self.text()?),
            3 => Ghost::Neg(Box::new(self.ghost(depth + 1)?)),
            4 => self.ghost_pair(4, depth)?,
            5 => self.ghost_pair(5, depth)?,
            6 => self.ghost_pair(6, depth)?,
            7 => self.ghost_pair(7, depth)?,
            8 => self.ghost_pair(8, depth)?,
            9 => self.ghost_pair(9, depth)?,
            10 => self.ghost_pair(10, depth)?,
            11 => self.ghost_pair(11, depth)?,
            12 => self.ghost_pair(12, depth)?,
            13 => self.ghost_pair(13, depth)?,
            14 => Ghost::Not(Box::new(self.ghost(depth + 1)?)),
            15 => {
                let c = Box::new(self.ghost(depth + 1)?);
                let t = Box::new(self.ghost(depth + 1)?);
                let e = Box::new(self.ghost(depth + 1)?);
                Ghost::If(c, t, e)
            }
            16 => Ghost::BitLen(Box::new(self.ghost(depth + 1)?)),
            17 => Ghost::Pow2(Box::new(self.ghost(depth + 1)?)),
            18 => Ghost::SizeOf(self.text()?),
            19 => Ghost::AlignOf(self.text()?),
            20 => {
                let a = self.text()?;
                let b = self.text()?;
                Ghost::OffsetOf(a, b)
            }
            21 => Ghost::LenOf(self.text()?),
            other => return Err(format!("unknown ghost tag {other}")),
        })
    }

    fn ghost_pair(&mut self, tag: u8, depth: u32) -> Result<Ghost, String> {
        let a = Box::new(self.ghost(depth + 1)?);
        let b = Box::new(self.ghost(depth + 1)?);
        Ok(match tag {
            4 => Ghost::Add(a, b),
            5 => Ghost::Sub(a, b),
            6 => Ghost::Mul(a, b),
            7 => Ghost::Div(a, b),
            8 => Ghost::Rem(a, b),
            9 => Ghost::Eq(a, b),
            10 => Ghost::Lt(a, b),
            11 => Ghost::Le(a, b),
            12 => Ghost::And(a, b),
            13 => Ghost::Or(a, b),
            _ => unreachable!("ghost_pair tags are 4..=13"),
        })
    }

    fn value(&mut self, depth: u32) -> Result<Value, String> {
        if depth > MAX_DEPTH {
            return Err("certificate nesting exceeds the depth bound".into());
        }
        Ok(match self.byte()? {
            0 => Value::Int(self.i128()?),
            1 => Value::Bool(self.boolean()?),
            2 => Value::Unit,
            3 => {
                let n = self.count()?;
                let mut fields = BTreeMap::new();
                for _ in 0..n {
                    let name = self.text()?;
                    let fv = self.value(depth + 1)?;
                    if fields.insert(name, fv).is_some() {
                        return Err("struct value repeats a field".into());
                    }
                }
                Value::Struct(fields)
            }
            4 => {
                let name = self.text()?;
                let n = self.count()?;
                let mut args = Vec::with_capacity(n);
                for _ in 0..n {
                    args.push(self.value(depth + 1)?);
                }
                Value::Enum(name, args)
            }
            5 => {
                let n = self.count()?;
                let mut items = Vec::with_capacity(n);
                for _ in 0..n {
                    items.push(self.value(depth + 1)?);
                }
                Value::Array(items)
            }
            6 => Value::Str(self.text()?),
            other => return Err(format!("unknown value tag {other}")),
        })
    }

    fn const_cert(&mut self, depth: u32) -> Result<ConstCert, String> {
        Ok(ConstCert {
            expr: self.ghost(depth + 1)?,
            value: self.value(depth + 1)?,
            fuel: self.uvarint()?,
        })
    }

    fn axiom_app(&mut self) -> Result<AxiomApp, String> {
        let lemma = self.text()?;
        let n = self.count()?;
        let mut args = Vec::with_capacity(n);
        for _ in 0..n {
            args.push(self.i128()?);
        }
        let clause = self.usize()?;
        let monoid = if self.boolean()? {
            Some(self.monoid_prop()?)
        } else {
            None
        };
        Ok(AxiomApp {
            lemma,
            args,
            clause,
            monoid,
        })
    }

    fn lemma_fact(&mut self) -> Result<LemmaFact, String> {
        let name = self.text()?;
        let params = self.strings()?;
        let n = self.count()?;
        let mut requires = Vec::with_capacity(n);
        for _ in 0..n {
            requires.push(self.lin_expr()?);
        }
        let n = self.count()?;
        let mut ensures = Vec::with_capacity(n);
        for _ in 0..n {
            ensures.push(self.lin_expr()?);
        }
        let n = self.count()?;
        let mut monoid_ensures = Vec::with_capacity(n);
        for _ in 0..n {
            monoid_ensures.push(self.monoid_prop()?);
        }
        Ok(LemmaFact {
            name,
            params,
            requires,
            ensures,
            monoid_ensures,
        })
    }

    fn receipt(&mut self) -> Result<CertReceipt, String> {
        Ok(CertReceipt {
            core_function: self.text()?,
            obligation: self.u32()?,
            kind: self.text()?,
            goal: self.goal()?,
            cert: self.proof_cert(0)?,
            cert_hash: self.text()?,
            lir_function: self.u32()?,
            lir_region: self.u32()?,
            lir_ordinal: self.u32()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::term::Fraction;

    fn sample_goal() -> Goal {
        let mut g = Goal::new("x + y <= 10");
        g.hypotheses
            .push(Constraint::le(LinExpr::var("x"), "x <= 0"));
        g.conclusion = Constraint::le(LinExpr::var("x"), "goal");
        g = g.with_range(
            "y",
            VarRange {
                lo: Some(-3),
                hi: Some(9),
                integer: true,
            },
        );
        let pool_entry = Summary {
            fact: LinExpr::var("x"),
            premises: vec![LinExpr::var("x")],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction {
                num: 1,
                den: 1,
            }]))),
        };
        g.summaries.push(Rc::new(pool_entry));
        g.summary_len = 1;
        g.summary_roots = vec![0];
        g
    }

    fn sample_bundle() -> CertBundleData {
        let goal = sample_goal();
        let cert = ProofCert::Compose(vec![
            ProofCert::FarkasLia(LiaTree::Branch {
                var: "x".into(),
                pivot: 0,
                then_tree: Box::new(LiaTree::Leaf(Farkas::plain(vec![Fraction {
                    num: 1,
                    den: 2,
                }]))),
                else_tree: Box::new(LiaTree::Leaf(Farkas {
                    weights: vec![],
                    goal_weight: Fraction { num: 0, den: 1 },
                })),
            }),
            ProofCert::BitInterval(BitCert {
                facts: vec![BitFact {
                    target: "y".into(),
                    interval: Interval {
                        lo: Some(0),
                        hi: Some(3),
                    },
                    rule: BitRule::Shl {
                        src: "y".into(),
                        amount: 2,
                    },
                }],
            }),
            ProofCert::ConstEval(ConstCert {
                expr: Ghost::Add(Box::new(Ghost::Int(2)), Box::new(Ghost::Var("x".into()))),
                value: Value::Enum(
                    "Ok".into(),
                    vec![Value::Array(vec![Value::Bool(true), Value::Unit])],
                ),
                fuel: 12,
            }),
        ]);
        let hash = receipt_hash(&goal, &cert).expect("receipt hash encodes");
        CertBundleData {
            core_functions: vec!["aa".into()],
            providers: vec![],
            erased_from: vec!["bb".into()],
            lemmas: vec![LemmaFact {
                name: "add_comm".into(),
                params: vec!["x".into()],
                requires: vec![LinExpr::var("x")],
                ensures: vec![LinExpr::var("x")],
                monoid_ensures: vec![MonoidProp::Associative { op: "+".into() }],
            }],
            receipts: vec![CertReceipt {
                core_function: "bb".into(),
                obligation: 3,
                kind: "FarkasLia".into(),
                goal,
                cert,
                cert_hash: hash,
                lir_function: 0,
                lir_region: 0,
                lir_ordinal: 0,
            }],
        }
    }

    #[test]
    fn bundle_bytes_round_trip_canonically() {
        let data = sample_bundle();
        let bytes = encode_bundle(&data).expect("encode");
        let decoded = decode_bundle(&bytes).expect("decode");
        // One spelling per value: re-encoding is the identity on bytes.
        assert_eq!(encode_bundle(&decoded).expect("re-encode"), bytes);
        assert_eq!(decoded.core_functions, data.core_functions);
        assert_eq!(decoded.erased_from, data.erased_from);
        assert_eq!(decoded.lemmas[0].name, "add_comm");
        let (want, got) = (&data.receipts[0], &decoded.receipts[0]);
        assert_eq!(got.cert, want.cert);
        assert_eq!(got.goal.cert_seed(), want.goal.cert_seed());
        assert_eq!(got.cert_hash, want.cert_hash);
        assert_eq!(got.lir_ordinal, want.lir_ordinal);
        // The checker sees the same goal the producer stated.
        assert_eq!(
            lattice_core::cert_check::check_proof(
                &got.goal,
                &got.cert,
                &lemma_table(&decoded.lemmas)
            )
            .is_ok(),
            lattice_core::cert_check::check_proof(
                &want.goal,
                &want.cert,
                &lemma_table(&data.lemmas)
            )
            .is_ok()
        );
    }

    #[test]
    fn truncated_bundles_are_errors_not_panics() {
        let bytes = encode_bundle(&sample_bundle()).expect("encode");
        for cut in 0..bytes.len() {
            assert!(
                decode_bundle(&bytes[..cut]).is_err(),
                "prefix of {cut} bytes must not decode"
            );
        }
        assert!(decode_bundle(&bytes).is_ok());
        let mut trailed = bytes.clone();
        trailed.push(0);
        assert!(
            decode_bundle(&trailed).is_err(),
            "trailing byte must refuse"
        );
    }

    #[test]
    fn depth_bomb_is_refused() {
        let mut cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![])));
        for _ in 0..(MAX_DEPTH + 8) {
            cert = ProofCert::Compose(vec![cert]);
        }
        let mut data = sample_bundle();
        data.receipts[0].cert = cert;
        assert!(
            encode_bundle(&data).is_err(),
            "encoding must refuse the bomb"
        );
    }
}
