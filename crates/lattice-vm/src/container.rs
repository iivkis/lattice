//! The `.latb` container and its PCC gate (SPEC §11.4).
//!
//! Envelope layout, byte for byte:
//!
//! ```text
//! LATB <version>\n
//! canonical_hash <hex>\n
//! lir_hash <hex>\n
//! manifest_hash <hex>\n
//! caps <a,b,c|- >\n
//! bundle <yes|no>\n
//! payload <len>\n
//! <len payload bytes>
//! certs <len>\n                (only when `bundle` is `yes`)
//! <len certificate-bundle bytes>
//! sig <len>\n
//! <len signature bytes>
//! ```
//!
//! The signed region is every byte up to and including the payload — `optional_sig`
//! is the only part excluded, exactly as §11.4 requires — prefixed with
//! `DOMAIN_SIG`.
//!
//! Two ways in: a trusted public key (`--trusted-pubkey`, `E8001` on mismatch), or
//! full TCB verification through [`Tcb`]. Either way the capability mask must be a
//! subset of the manifest's `[capabilities] allowed`, and any `--caps` grant must be
//! a subset of the mask (`E8002`).

use crate::cert_ser;
use crate::ed25519::{self, PublicKey, SecretKey, Signature};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::hex::encode as hex;
use lattice_ast::manifest::Manifest;
use lattice_ast::Span;
use lattice_core::cert_check::check_proof;
use lattice_lir::lir::{LirInstr, LirProgram};

/// The format version written and accepted (§2.4).
pub const FORMAT_VERSION: u32 = 3;

/// The container magic.
pub const MAGIC: &[u8; 4] = b"LATB";

/// §11.4: the payload begins with `FORMAT_VERSION=3`. The rest of the payload is
/// defined by its producer (the envelope treats it as opaque bytes), and the
/// producer `lat build --target lbc` writes uses [`payload_of_source`].
pub const PAYLOAD_VERSION: &[u8] = b"FORMAT_VERSION=3\n";

/// A payload carrying a program's checked source. `lat run x.latb` re-derives the
/// Core and the LIR from it and compares both hashes with the claims (the §11.4
/// TCB step `lir == erase(core)`), so an edited payload is refused rather than
/// run. This is the historical form and stays readable.
pub fn payload_of_source(source: &str) -> Vec<u8> {
    let mut out = PAYLOAD_VERSION.to_vec();
    out.extend_from_slice(source.as_bytes());
    out
}

/// A payload carrying a decode-ready LIR program (`lattice_lir::payload`).
///
/// It is the same container, the same claims and the same mask: only the kind of
/// payload changes (`docs/design/DIRECTION.md` §11, D-95). The kind line sits inside the
/// `FORMAT_VERSION=3` payload that §11.4 reserves, and it cannot collide with a
/// source payload: no program's first line is `LATTICE_LIR=…`, because that is not
/// Lattice syntax.
pub fn payload_of_lir(program: &LirProgram) -> Result<Vec<u8>, Diagnostic> {
    let mut out = PAYLOAD_VERSION.to_vec();
    out.extend_from_slice(lattice_lir::payload::MAGIC);
    out.extend_from_slice(&lattice_lir::payload::encode(program)?);
    Ok(out)
}

/// What a payload turned out to be.
pub enum Payload<'a> {
    /// Checked source, to be re-derived and verified by the reader.
    Source(&'a str),
    /// A decoded and linearly verified LIR program. Boxed: a program is a heap
    /// structure, and the other variant is a borrowed slice.
    Lir(Box<LirProgram>),
}

/// Read a payload of either form.
///
/// The LIR form is decoded and *verified* here, because the decode alone answers
/// "can these bytes be read", not "is this a program": `lattice_lir::payload::verify`
/// is the trust step for this form, and a caller that ran a program without it
/// would be trusting the sender (`docs/perf/BENCH.md` §2.16).
pub fn payload_of(bytes: &[u8]) -> Result<Payload<'_>, Diagnostic> {
    let Some(rest) = bytes.strip_prefix(PAYLOAD_VERSION) else {
        return Err(bundle_error(
            "bundle payload is not `FORMAT_VERSION=3` + source or LIR; refusing to guess its form",
        )
        .with_subcode("LATB_VERSION"));
    };
    if let Some(body) = rest.strip_prefix(lattice_lir::payload::MAGIC) {
        let program = lattice_lir::payload::decode(body)?;
        lattice_lir::payload::verify(body, &program)?;
        return Ok(Payload::Lir(Box::new(program)));
    }
    let src = std::str::from_utf8(rest).map_err(|_| {
        bundle_error("bundle payload is not valid UTF-8 source").with_subcode("LATB")
    })?;
    Ok(Payload::Source(src))
}

/// The source a payload carries, or a diagnostic when the payload is not one this
/// toolchain produces (a foreign or older bundle is refused, never guessed at).
pub fn source_of_payload(payload: &[u8]) -> Result<&str, Diagnostic> {
    let Some(rest) = payload.strip_prefix(PAYLOAD_VERSION) else {
        return Err(bundle_error(
            "bundle payload is not `FORMAT_VERSION=3` + source; refusing to guess its form",
        )
        .with_subcode("LATB_VERSION"));
    };
    std::str::from_utf8(rest)
        .map_err(|_| bundle_error("bundle payload is not valid UTF-8 source").with_subcode("LATB"))
}

/// The signature domain separation tag (§2.4).
pub const DOMAIN_SIG: &[u8] = b"LATTICE_LATB_SIG_V3";

/// What a bundle claims about itself. The verifier checks each claim; nothing here
/// is trusted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub canonical_hash: String,
    pub lir_hash: String,
    pub manifest_hash: String,
    /// The capability mask the bundle declares.
    pub caps: Vec<String>,
    /// Whether a certificate bundle is attached.
    pub has_bundle: bool,
}

impl Claim {
    fn encode(&self) -> String {
        format!(
            "LATB {}\ncanonical_hash {}\nlir_hash {}\nmanifest_hash {}\ncaps {}\nbundle {}\n",
            FORMAT_VERSION,
            self.canonical_hash,
            self.lir_hash,
            self.manifest_hash,
            if self.caps.is_empty() {
                "-".to_string()
            } else {
                self.caps.join(",")
            },
            if self.has_bundle { "yes" } else { "no" }
        )
    }
}

/// A parsed bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Container {
    pub claim: Claim,
    pub payload: Vec<u8>,
    /// The §11.4 certificate bundle (D-96): discharged-obligation receipts for
    /// a LIR-form payload. Present exactly when `claim.has_bundle` is set; the
    /// signature covers it because it sits inside `signed_region`.
    pub certs: Option<Vec<u8>>,
    pub sig: Option<Signature>,
}

impl Container {
    pub fn new(claim: Claim, payload: Vec<u8>) -> Container {
        Container {
            claim,
            payload,
            certs: None,
            sig: None,
        }
    }

    /// A bundle carrying its certificate bundle (the claim must say
    /// `has_bundle`, or the bytes will not parse back).
    pub fn new_certified(claim: Claim, payload: Vec<u8>, certs: Vec<u8>) -> Container {
        Container {
            claim,
            payload,
            certs: Some(certs),
            sig: None,
        }
    }

    /// The bytes covered by the signature: header, claim and payload.
    pub fn signed_region(&self) -> Vec<u8> {
        let mut out = self.claim.encode().into_bytes();
        out.extend_from_slice(format!("payload {}\n", self.payload.len()).as_bytes());
        out.extend_from_slice(&self.payload);
        if let Some(certs) = &self.certs {
            out.extend_from_slice(format!("certs {}\n", certs.len()).as_bytes());
            out.extend_from_slice(certs);
        }
        out
    }

    fn signing_message(&self) -> Vec<u8> {
        let mut msg = DOMAIN_SIG.to_vec();
        msg.extend_from_slice(&self.signed_region());
        msg
    }

    pub fn sign(&mut self, key: &SecretKey) {
        self.sig = Some(key.sign(&self.signing_message()));
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.signed_region();
        match &self.sig {
            Some(sig) => {
                out.extend_from_slice(b"sig 64\n");
                out.extend_from_slice(&sig.0);
            }
            None => out.extend_from_slice(b"sig 0\n"),
        }
        out
    }

    /// Parse a bundle. Every malformed byte is rejected: a container that cannot be
    /// read is not "repaired" into one that can.
    pub fn parse(bytes: &[u8]) -> Result<Container, Diagnostic> {
        let bad = |m: &str| bundle_error(m);
        let mut cur = 0usize;
        let line = |cur: &mut usize| -> Option<String> {
            let start = *cur;
            while *cur < bytes.len() && bytes[*cur] != b'\n' {
                *cur += 1;
            }
            if *cur >= bytes.len() {
                return None;
            }
            let s = std::str::from_utf8(&bytes[start..*cur]).ok()?.to_string();
            *cur += 1;
            Some(s)
        };

        let head = line(&mut cur).ok_or_else(|| bad("truncated .latb header"))?;
        let hf: Vec<&str> = head.split(' ').collect();
        if hf.len() != 2 || hf[0].as_bytes() != MAGIC {
            return Err(bad("not a .latb bundle"));
        }
        let version: u32 = hf[1].parse().map_err(|_| bad("unreadable .latb version"))?;
        if version != FORMAT_VERSION {
            return Err(bad(&format!(
                ".latb version {version} rejected; this build accepts {FORMAT_VERSION} only \
                 (re-pack the bundle with `lat pack`)"
            ))
            .with_subcode("LATB_VERSION"));
        }

        let field = |name: &str, cur: &mut usize| -> Result<String, Diagnostic> {
            let l = line(cur).ok_or_else(|| bad("truncated .latb header"))?;
            let mut it = l.splitn(2, ' ');
            let k = it.next().unwrap_or("");
            let v = it.next().unwrap_or("");
            if k != name {
                return Err(bad(&format!("expected `{name}` field, found `{k}`")));
            }
            Ok(v.to_string())
        };

        let canonical_hash = field("canonical_hash", &mut cur)?;
        let lir_hash = field("lir_hash", &mut cur)?;
        let manifest_hash = field("manifest_hash", &mut cur)?;
        let caps_s = field("caps", &mut cur)?;
        let bundle_s = field("bundle", &mut cur)?;
        let len_s = field("payload", &mut cur)?;
        let plen: usize = len_s
            .parse()
            .map_err(|_| bad("unreadable payload length"))?;
        if cur + plen > bytes.len() {
            return Err(bad("payload runs past the end of the bundle"));
        }
        let payload = bytes[cur..cur + plen].to_vec();
        cur += plen;

        // The certificate bundle (§11.4, D-96): present exactly when the claim
        // says `bundle yes`, and covered by the signature because it sits in
        // the signed region. A claim that promises a bundle the bytes do not
        // carry (or the reverse) is a malformed container, not a choice.
        let certs = if bundle_s == "yes" {
            let clen_s = field("certs", &mut cur)?;
            let clen: usize = clen_s
                .parse()
                .map_err(|_| bad("unreadable certificate length"))?;
            if cur + clen > bytes.len() {
                return Err(bad("certificate bundle runs past the end of the container"));
            }
            let c = bytes[cur..cur + clen].to_vec();
            cur += clen;
            Some(c)
        } else {
            None
        };

        let sig_len_s = field("sig", &mut cur)?;
        let slen: usize = sig_len_s
            .parse()
            .map_err(|_| bad("unreadable signature length"))?;
        let sig = match slen {
            0 => None,
            64 => {
                if cur + 64 > bytes.len() {
                    return Err(bad("signature runs past the end of the bundle"));
                }
                let mut b = [0u8; 64];
                b.copy_from_slice(&bytes[cur..cur + 64]);
                cur += 64;
                Some(Signature(b))
            }
            _ => return Err(bad("a signature is 64 bytes")),
        };
        if cur != bytes.len() {
            return Err(bad("trailing bytes after the signature"));
        }

        Ok(Container {
            claim: Claim {
                canonical_hash,
                lir_hash,
                manifest_hash,
                caps: if caps_s == "-" {
                    Vec::new()
                } else {
                    caps_s.split(',').map(|s| s.to_string()).collect()
                },
                has_bundle: bundle_s == "yes",
            },
            payload,
            certs,
            sig,
        })
    }
}

fn bundle_error(message: &str) -> Diagnostic {
    Diagnostic::new(ErrorCode::Bundle, Span::dummy(), message).with_subcode("LATB")
}

fn cap_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::RuntimeCap, Span::dummy(), message).with_subcode("CAP_DENIED")
}

/// How the caller wants the bundle trusted.
pub enum Trust<'a> {
    /// `--trusted-pubkey`: the signature must verify against this key (`E8001`).
    Pubkey(PublicKey),
    /// No key given: the full TCB check runs instead.
    Tcb(&'a dyn Tcb),
}

/// The TCB checks a bundle must pass without a trusted key: canonical hash,
/// `erase(core) == lir`, and the certificate bundle (§11.4).
pub trait Tcb {
    fn check(&self, claim: &Claim, payload: &[u8]) -> Result<(), Diagnostic>;
}

impl<F> Tcb for F
where
    F: Fn(&Claim, &[u8]) -> Result<(), Diagnostic>,
{
    fn check(&self, claim: &Claim, payload: &[u8]) -> Result<(), Diagnostic> {
        self(claim, payload)
    }
}

/// The hash that names a checked Core program: over the `#H` of every
/// function plus the provider set (`provider:<spelling>`), sorted, in the
/// canonical domain — the same shape `LirProgram::hash` has at the LIR layer,
/// so the two claims in a container name two different layers of one program.
/// The producer computes it from the Core it holds; the certificate checker
/// recomputes it from the bundle's declarations, so the formula lives here,
/// next to the checker that must agree with it byte for byte.
pub fn core_program_hash(functions: &[String], providers: &[String]) -> String {
    let mut strs: Vec<String> = functions.to_vec();
    strs.extend(providers.iter().map(|p| format!("provider:{p}")));
    strs.sort();
    lattice_ast::hash::domain_hash(lattice_ast::DOMAIN_CANON, strs.join("|").as_bytes()).hex
}

/// Is this instruction's overflow check removed by a certificate? Erasure
/// records the discharge in the opcode name (`*Nocheck`, §3.3), so a payload
/// that claims a discharge says so here — and the certificate bundle must
/// justify every such claim, receipt by receipt.
pub fn is_cert_claiming(instr: &LirInstr) -> bool {
    let op = match instr {
        LirInstr::Bin { op, .. }
        | LirInstr::BinK { op, .. }
        | LirInstr::Tern { op, .. }
        | LirInstr::Un { op, .. } => op,
        _ => return false,
    };
    op.ends_with("Nocheck")
}

/// The cert-claiming sites of a program: (function index, region id, ordinal
/// among the region's cert-claiming instructions), in program order.
fn cert_sites(program: &LirProgram) -> Vec<(u32, u32, u32)> {
    let mut sites = Vec::new();
    for (fi, f) in program.functions.iter().enumerate() {
        for region in &f.regions {
            let mut ordinal = 0u32;
            for instr in &region.instrs {
                if is_cert_claiming(instr) {
                    sites.push((fi as u32, region.id, ordinal));
                    ordinal += 1;
                }
            }
        }
    }
    sites
}

/// The §11.4 certificate-bundle check for a LIR-form payload (D-96). The
/// bundle's receipts are the evidence: every derivation is re-checked against
/// its stated goal, every cert-claiming instruction in the payload must be
/// covered by exactly one receipt, the erasure provenance of every function
/// must match the bundle's declaration, and the declarations must recompute
/// the envelope's `canonical_hash`. No Core program is present and none is
/// recomputed — the checker verifies properties of the payload and the chain
/// to the declared program, which is the deal the linear validator made
/// explicit: a receipt whose proof does not re-derive is a forged discharge.
pub fn verify_cert_bundle(
    claim: &Claim,
    program: &LirProgram,
    certs: &[u8],
) -> Result<(), Diagnostic> {
    let err = |m: String| bundle_error(&m);
    let data = cert_ser::decode_bundle(certs)
        .map_err(|e| err(format!("certificate bundle does not decode: {e}")))?;
    let reencoded = cert_ser::encode_bundle(&data)
        .map_err(|e| err(format!("certificate bundle does not re-encode: {e}")))?;
    if reencoded != certs {
        return Err(err(
            "certificate bundle is not canonical: re-encoding changes it".into(),
        ));
    }
    if core_program_hash(&data.core_functions, &data.providers) != claim.canonical_hash {
        return Err(err(format!(
            "certificate bundle does not name the declared Core program {}",
            claim.canonical_hash
        ))
        .with_subcode("CORE_MISMATCH"));
    }
    if program.hash().hex != claim.lir_hash {
        return Err(err(format!(
            "bundle lir_hash {} does not match the program in its payload {}",
            claim.lir_hash,
            program.hash().hex
        ))
        .with_subcode("LIR_MISMATCH"));
    }
    // Provenance, positionally: the payload does not carry `core_hash`
    // (decoding zeroes it), so the bundle declares one Core function per LIR
    // function, in payload order, and every receipt must name the Core
    // function declared for its own LIR function. The count binds the two
    // lists together; the envelope's `lir_hash` above binds the bodies.
    if data.erased_from.len() != program.functions.len() {
        return Err(err(
            "certificate bundle provenance does not match the payload's functions".into(),
        ));
    }
    for r in &data.receipts {
        let declared = data
            .erased_from
            .get(r.lir_function as usize)
            .is_some_and(|h| h == &r.core_function);
        if !declared {
            return Err(err(format!(
                "receipt for obligation {} names a Core function the bundle does not declare for its LIR function",
                r.obligation
            )));
        }
    }
    let mut sites = cert_sites(program);
    sites.sort();
    let mut receipt_sites: Vec<(u32, u32, u32)> = data
        .receipts
        .iter()
        .map(|r| (r.lir_function, r.lir_region, r.lir_ordinal))
        .collect();
    receipt_sites.sort();
    if receipt_sites != sites {
        return Err(err(format!(
            "certificate bundle covers {} cert-claiming instruction(s) but the payload makes {} claim(s)",
            receipt_sites.len(),
            sites.len()
        )));
    }
    let lemmas = cert_ser::lemma_table(&data.lemmas);
    for r in &data.receipts {
        let expect = cert_ser::receipt_hash(&r.goal, &r.cert).map_err(err)?;
        if expect != r.cert_hash {
            return Err(err(format!(
                "receipt for obligation {} does not bind its goal and certificate",
                r.obligation
            )));
        }
        check_proof(&r.goal, &r.cert, &lemmas).map_err(|e| {
            err(format!(
                "obligation {} certificate does not re-check: {}",
                r.obligation, e.message
            ))
        })?;
    }
    Ok(())
}

/// What verification established.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifiedBy {
    Signature,
    Tcb,
}

/// A bundle that passed PCC.
#[derive(Clone, Debug)]
pub struct Verified {
    pub claim: Claim,
    pub by: VerifiedBy,
    /// The capability mask, checked against the manifest and narrowed by `--caps`.
    pub caps: Vec<String>,
}

impl Verified {
    pub fn permits(&self, cap: &str) -> bool {
        self.caps.iter().any(|c| c == cap)
    }
}

/// The trust step alone (§11.4): the signature against `--trusted-pubkey`, or
/// the TCB check when no key is given. It does not look at capabilities, so it
/// is what `lat verify-bundle` can establish without a manifest.
pub fn establish_trust(container: &Container, trust: Trust<'_>) -> Result<VerifiedBy, Diagnostic> {
    Ok(match trust {
        Trust::Pubkey(pk) => {
            let Some(sig) = &container.sig else {
                return Err(
                    bundle_error("--trusted-pubkey given but the bundle is unsigned")
                        .with_subcode("UNSIGNED"),
                );
            };
            if !ed25519::verify(&pk, &container.signing_message(), sig) {
                return Err(bundle_error(
                    "bundle signature does not verify against --trusted-pubkey",
                )
                .with_subcode("BAD_SIG"));
            }
            VerifiedBy::Signature
        }
        Trust::Tcb(tcb) => {
            if container.sig.is_some() {
                // A signature without a key to check it against proves nothing; the
                // TCB path is used instead, and the bundle must carry its bundle.
                if !container.claim.has_bundle {
                    return Err(bundle_error(
                        "signed bundle without --trusted-pubkey must carry a certificate bundle",
                    )
                    .with_subcode("NO_BUNDLE"));
                }
            }
            tcb.check(&container.claim, &container.payload)?;
            VerifiedBy::Tcb
        }
    })
}

/// The PCC gate. `granted` is the `--caps` set from the command line (empty means
/// "whatever the bundle declares").
pub fn verify(
    container: &Container,
    trust: Trust<'_>,
    manifest: &Manifest,
    granted: &[String],
) -> Result<Verified, Diagnostic> {
    let by = establish_trust(container, trust)?;

    // Capability mask ⊆ manifest, then --caps ⊆ mask.
    for cap in &container.claim.caps {
        if !manifest.capabilities.iter().any(|c| c == cap) {
            return Err(cap_error(format!(
                "bundle requires capability `{cap}`, which the manifest does not allow"
            )));
        }
    }
    if !granted.is_empty() {
        for cap in granted {
            if !container.claim.caps.iter().any(|c| c == cap) {
                return Err(cap_error(format!(
                    "--caps grants `{cap}`, which the bundle does not declare"
                )));
            }
        }
    }

    Ok(Verified {
        claim: container.claim.clone(),
        by,
        caps: container.claim.caps.clone(),
    })
}

/// Check that a program matches the bundle's `lir_hash`.
pub fn check_lir(verified: &Verified, program: &LirProgram) -> Result<(), Diagnostic> {
    let h = program.hash();
    if h.hex != verified.claim.lir_hash {
        return Err(bundle_error(&format!(
            "bundle LIR hash {} does not match the loaded program {}",
            verified.claim.lir_hash, h.hex
        ))
        .with_subcode("LIR_MISMATCH"));
    }
    Ok(())
}

/// The manifest hash the bundle must pin.
pub fn manifest_hash(manifest: &Manifest) -> String {
    let mut enc = lattice_ast::hash::Encoder::new();
    enc.str(&manifest.name);
    enc.str(&manifest.version);
    enc.str(&manifest.edition);
    for c in &manifest.capabilities {
        enc.str(c);
    }
    enc.finish_hash().hex
}

/// Convenience: hash a payload.
pub fn payload_hash(payload: &[u8]) -> String {
    hex(&lattice_ast::hash::sha256(payload))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::manifest::Manifest;

    fn claim() -> Claim {
        Claim {
            canonical_hash: "aa".into(),
            lir_hash: "bb".into(),
            manifest_hash: "cc".into(),
            caps: vec!["sql".into()],
            has_bundle: false,
        }
    }

    fn manifest() -> Manifest {
        let mut m = Manifest::default_for("demo");
        m.capabilities = vec!["sql".into(), "net".into()];
        m
    }

    fn key(seed_byte: u8) -> SecretKey {
        SecretKey([seed_byte; 32])
    }

    #[test]
    fn a_source_payload_round_trips_and_refuses_other_versions() {
        let payload = payload_of_source("pub fn main() -> u64 { 1u64 }\n");
        assert!(payload.starts_with(b"FORMAT_VERSION=3\n"));
        assert_eq!(
            source_of_payload(&payload).expect("source"),
            "pub fn main() -> u64 { 1u64 }\n"
        );
        // A payload from another producer is refused, not guessed at: the first
        // byte of a container's payload is a promise about its form.
        let old = source_of_payload(b"FORMAT_VERSION=2\nfn main").expect_err("version");
        assert_eq!(old.code, lattice_ast::diag::ErrorCode::Bundle);
        let not_source = source_of_payload(b"FORMAT_VERSION=3\n\xff\xfe").expect_err("utf8");
        assert_eq!(not_source.subcode, Some("LATB"));
    }

    #[test]
    fn bundles_round_trip() {
        let c = Container::new(claim(), b"payload-text".to_vec());
        let bytes = c.encode();
        let back = Container::parse(&bytes).expect("parse");
        assert_eq!(back, c);
    }

    #[test]
    fn a_signature_verifies_against_its_key() {
        let mut c = Container::new(claim(), b"x".to_vec());
        let sk = key(7);
        c.sign(&sk);
        let bytes = c.encode();
        let parsed = Container::parse(&bytes).expect("parse");
        let v = verify(&parsed, Trust::Pubkey(sk.public_key()), &manifest(), &[]).expect("verify");
        assert_eq!(v.by, VerifiedBy::Signature);
        assert!(v.permits("sql"));
    }

    #[test]
    fn a_foreign_key_is_refused_with_e8001() {
        let mut c = Container::new(claim(), b"x".to_vec());
        c.sign(&key(7));
        let d = verify(
            &Container::parse(&c.encode()).unwrap(),
            Trust::Pubkey(key(8).public_key()),
            &manifest(),
            &[],
        )
        .expect_err("must reject");
        assert_eq!(d.code, ErrorCode::Bundle);
        assert_eq!(d.code.code(), "E8001");
        assert_eq!(d.subcode, Some("BAD_SIG"));
    }

    #[test]
    fn a_tampered_payload_breaks_the_signature() {
        let sk = key(3);
        let mut c = Container::new(claim(), b"x".to_vec());
        c.sign(&sk);
        c.payload = b"y".to_vec();
        let d = verify(&c, Trust::Pubkey(sk.public_key()), &manifest(), &[]).expect_err("reject");
        assert_eq!(d.subcode, Some("BAD_SIG"));
    }

    #[test]
    fn an_unsigned_bundle_needs_a_tcb() {
        let c = Container::new(claim(), b"x".to_vec());
        let halt = |_: &Claim, _: &[u8]| {
            Err(
                bundle_error("no TCB verifier available: refusing to execute an unverified bundle")
                    .with_subcode("PCC_UNAVAILABLE"),
            )
        };
        let d = verify(&c, Trust::Tcb(&halt), &manifest(), &[]).expect_err("reject");
        assert_eq!(d.code.code(), "E8001");
        assert_eq!(d.subcode, Some("PCC_UNAVAILABLE"));
    }

    #[test]
    fn a_certified_bundle_round_trips_and_claim_must_agree() {
        let mut cl = claim();
        cl.has_bundle = true;
        let c = Container::new_certified(cl, b"x".to_vec(), vec![1, 2, 3]);
        assert_eq!(Container::parse(&c.encode()).expect("parse"), c);
        // The claim promises a bundle the bytes do not carry: refuse, don't guess.
        let mut lying = claim();
        lying.has_bundle = true;
        let liar = Container {
            claim: lying,
            payload: b"x".to_vec(),
            certs: None,
            sig: None,
        };
        assert!(Container::parse(&liar.encode()).is_err());
        // And the reverse: bytes carrying a bundle the claim denies.
        let mut denied = c.clone();
        denied.claim.has_bundle = false;
        assert!(Container::parse(&denied.encode()).is_err());
    }

    #[test]
    fn a_tcb_that_accepts_lets_the_bundle_through() {
        let c = Container::new(claim(), b"x".to_vec());
        let ok = |_: &Claim, _: &[u8]| Ok(());
        let v = verify(&c, Trust::Tcb(&ok), &manifest(), &[]).expect("verify");
        assert_eq!(v.by, VerifiedBy::Tcb);
    }

    #[test]
    fn an_undeclared_capability_is_refused_with_e8002() {
        let mut cl = claim();
        cl.caps.push("fs".into());
        let c = Container::new(cl, b"x".to_vec());
        let ok = |_: &Claim, _: &[u8]| Ok(());
        let d = verify(&c, Trust::Tcb(&ok), &manifest(), &[]).expect_err("reject");
        assert_eq!(d.code, ErrorCode::RuntimeCap);
        assert_eq!(d.code.code(), "E8002");
    }

    #[test]
    fn a_cli_grant_wider_than_the_bundle_is_refused_with_e8002() {
        let c = Container::new(claim(), b"x".to_vec());
        let ok = |_: &Claim, _: &[u8]| Ok(());
        let d = verify(&c, Trust::Tcb(&ok), &manifest(), &["net".to_string()]).expect_err("reject");
        assert_eq!(d.code.code(), "E8002");
    }

    #[test]
    fn a_cli_grant_inside_the_mask_is_fine() {
        let c = Container::new(claim(), b"x".to_vec());
        let ok = |_: &Claim, _: &[u8]| Ok(());
        verify(&c, Trust::Tcb(&ok), &manifest(), &["sql".to_string()]).expect("verify");
    }

    #[test]
    fn wrong_versions_are_rejected_with_a_migration_hint() {
        let text =
            String::from_utf8(Container::new(claim(), b"x".to_vec()).encode()).expect("utf8");
        let old = text.replacen("LATB 3", "LATB 2", 1).into_bytes();
        let d = Container::parse(&old).expect_err("reject");
        assert_eq!(d.subcode, Some("LATB_VERSION"));
        assert!(d.message.contains("lat pack"));
    }

    #[test]
    fn malformed_containers_are_rejected_not_repaired() {
        assert!(Container::parse(b"nonsense").is_err());
        assert!(Container::parse(b"").is_err());
        let mut good = Container::new(claim(), b"abc".to_vec()).encode();
        good.extend_from_slice(b"trailing");
        assert!(
            Container::parse(&good).is_err(),
            "trailing bytes are an error"
        );
        let truncated = Container::new(claim(), b"abc".to_vec()).encode();
        assert!(Container::parse(&truncated[..truncated.len() - 20]).is_err());
    }
}
