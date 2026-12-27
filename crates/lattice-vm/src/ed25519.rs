//! Ed25519 verify (and sign, for tests and `lat pack`) — hand-rolled, no crates
//! (SPEC §2.4, §11.4).
//!
//! The `.latb` bundle signature is `Ed25519(DOMAIN_SIG ‖ payload)` over every byte
//! of the payload except the optional signature field. This module is deliberately
//! boring: a 256-bit bignum, Edwards arithmetic in extended coordinates, and
//! SHA-512, none of which is allowed to panic on attacker-chosen input — malformed
//! points and out-of-range scalars are *rejected*, never repaired.

#![allow(clippy::needless_range_loop)]

use lattice_ast::hex::encode as hex;

type U256 = [u32; 8];

/// p = 2^255 − 19.
const P: U256 = [
    0xffff_ffed,
    0xffff_ffff,
    0xffff_ffff,
    0xffff_ffff,
    0xffff_ffff,
    0xffff_ffff,
    0xffff_ffff,
    0x7fff_ffff,
];

/// The group order L = 2^252 + 27742317777372353535851937790883648493.
const L: U256 = [
    0x5cf5_d3ed,
    0x5812_631a,
    0xa2f7_9cd6,
    0x14de_f9de,
    0x0000_0000,
    0x0000_0000,
    0x0000_0000,
    0x1000_0000,
];

/// d = −121665/121666 mod p, little-endian.
const D_LE: [u8; 32] = [
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70, 0x00,
    0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52,
];

/// √−1 mod p.
const SQRT_M1_LE: [u8; 32] = [
    0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4, 0x78, 0xe4, 0x2f, 0xad, 0x06, 0x18, 0x43, 0x2f,
    0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b, 0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b,
];

/// The base point B.
const BX_LE: [u8; 32] = [
    0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
    0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
];
const BY_LE: [u8; 32] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];

// ---------------------------------------------------------------- bignum ----

fn from_le(b: &[u8; 32]) -> U256 {
    let mut r = [0u32; 8];
    for i in 0..8 {
        r[i] = u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
    }
    r
}

fn to_le(a: &U256) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&a[i].to_le_bytes());
    }
    out
}

fn is_zero(a: &U256) -> bool {
    a.iter().all(|&x| x == 0)
}

fn lt(a: &U256, b: &U256) -> bool {
    for i in (0..8).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

fn sub(a: &U256, b: &U256) -> U256 {
    let mut r = [0u32; 8];
    let mut borrow = 0u64;
    for i in 0..8 {
        let x = a[i] as u64;
        let y = b[i] as u64 + borrow;
        if x >= y {
            r[i] = (x - y) as u32;
            borrow = 0;
        } else {
            r[i] = ((1u64 << 32) + x - y) as u32;
            borrow = 1;
        }
    }
    r
}

fn add(a: &U256, b: &U256) -> U256 {
    let mut r = [0u32; 8];
    let mut carry = 0u64;
    for i in 0..8 {
        let s = a[i] as u64 + b[i] as u64 + carry;
        r[i] = s as u32;
        carry = s >> 32;
    }
    r
}

fn mul_wide(a: &U256, b: &U256) -> [u32; 16] {
    let mut t = [0u64; 16];
    for i in 0..8 {
        let mut carry = 0u64;
        for j in 0..8 {
            let cur = t[i + j] + (a[i] as u64) * (b[j] as u64) + carry;
            t[i + j] = cur & 0xffff_ffff;
            carry = cur >> 32;
        }
        let mut k = i + 8;
        while carry > 0 && k < 16 {
            let cur = t[k] + carry;
            t[k] = cur & 0xffff_ffff;
            carry = cur >> 32;
            k += 1;
        }
    }
    let mut out = [0u32; 16];
    for i in 0..16 {
        out[i] = t[i] as u32;
    }
    out
}

/// `a mod m` for a 256-bit `a`, by shift-and-subtract. Correct for any `m` with the
/// top bit clear, which both p and L satisfy.
fn reduce(a: &U256, m: &U256) -> U256 {
    let mut rem = [0u32; 8];
    for i in (0..256).rev() {
        // rem = rem*2 + bit_i(a)
        let bit = (a[i / 32] >> (i % 32)) & 1;
        let mut carry = bit as u64;
        for limb in rem.iter_mut() {
            let v = ((*limb as u64) << 1) | carry;
            *limb = v as u32;
            carry = v >> 32;
        }
        if !lt(&rem, m) {
            rem = sub(&rem, m);
        }
    }
    rem
}

/// `a mod m` where `a` is the 512-bit product of two 256-bit values.
fn reduce_wide(a: &[u32; 16], m: &U256) -> U256 {
    let mut rem = [0u32; 8];
    for i in (0..512).rev() {
        let bit = (a[i / 32] >> (i % 32)) & 1;
        let mut carry = bit as u64;
        for limb in rem.iter_mut() {
            let v = ((*limb as u64) << 1) | carry;
            *limb = v as u32;
            carry = v >> 32;
        }
        if !lt(&rem, m) {
            rem = sub(&rem, m);
        }
    }
    rem
}

// ------------------------------------------------------------ field ops ----

fn fadd(a: &U256, b: &U256) -> U256 {
    let s = add(a, b);
    // Both inputs are reduced (< p < 2^255), so the sum cannot wrap 2^256.
    if lt(&s, &P) {
        s
    } else {
        sub(&s, &P)
    }
}

fn fsub(a: &U256, b: &U256) -> U256 {
    if lt(a, b) {
        let t = add(a, &P);
        // `t` may itself wrap if a + p > 2^256; p < 2^255 so a + p < 2^256 + 2^255
        // only when a is near 2^256, which cannot happen for reduced inputs.
        sub(&t, b)
    } else {
        sub(a, b)
    }
}

fn fmul(a: &U256, b: &U256) -> U256 {
    reduce_wide(&mul_wide(a, b), &P)
}

fn fpow(a: &U256, e: &[u8; 32]) -> U256 {
    let mut r = [0u32; 8];
    r[0] = 1;
    for i in (0..256).rev() {
        r = fmul(&r, &r);
        if (e[i / 8] >> (i % 8)) & 1 == 1 {
            r = fmul(&r, a);
        }
    }
    r
}

fn finv(a: &U256) -> U256 {
    // p − 2
    let mut e = to_le(&P);
    e[0] -= 2;
    fpow(a, &e)
}

fn fneg(a: &U256) -> U256 {
    if is_zero(a) {
        [0; 8]
    } else {
        sub(&P, a)
    }
}

// --------------------------------------------------------------- points -----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    x: U256,
    y: U256,
    z: U256,
    t: U256,
}

fn fe(n: u8) -> U256 {
    let mut b = [0u8; 32];
    b[0] = n;
    from_le(&b)
}

impl Point {
    fn identity() -> Point {
        Point {
            x: [0; 8],
            y: fe(1),
            z: fe(1),
            t: [0; 8],
        }
    }

    fn base() -> Point {
        let x = from_le(&BX_LE);
        let y = from_le(&BY_LE);
        Point {
            x,
            y,
            z: fe(1),
            t: fmul(&x, &y),
        }
    }

    /// Extended-coordinate addition, `a = −1` (`add-2008-hwcd-3`).
    fn add(&self, other: &Point) -> Point {
        let a = fmul(&fsub(&self.y, &self.x), &fsub(&other.y, &other.x));
        let b = fmul(&fadd(&self.y, &self.x), &fadd(&other.y, &other.x));
        let c = fmul(&fmul(&from_le(&D_LE), &fe(2)), &fmul(&self.t, &other.t));
        let d = fmul(&fe(2), &fmul(&self.z, &other.z));
        let e = fsub(&b, &a);
        let f = fsub(&d, &c);
        let g = fadd(&d, &c);
        let h = fadd(&b, &a);
        Point {
            x: fmul(&e, &f),
            y: fmul(&g, &h),
            t: fmul(&e, &h),
            z: fmul(&f, &g),
        }
    }

    /// Extended-coordinate doubling, `a = −1` (`dbl-2008-hwcd`).
    fn double(&self) -> Point {
        let a = fmul(&self.x, &self.x);
        let b = fmul(&self.y, &self.y);
        let c = fmul(&fe(2), &fmul(&self.z, &self.z));
        let h = fadd(&a, &b);
        let e = fsub(&fmul(&fadd(&self.x, &self.y), &fadd(&self.x, &self.y)), &h);
        let g = fsub(&b, &a);
        let f = fsub(&g, &c);
        let hh = fsub(&fneg(&a), &b);
        Point {
            x: fmul(&e, &f),
            y: fmul(&g, &hh),
            t: fmul(&e, &hh),
            z: fmul(&f, &g),
        }
    }

    fn scalarmult(&self, s: &U256) -> Point {
        let mut acc = Point::identity();
        let mut addend = *self;
        for i in 0..256 {
            if (s[i / 32] >> (i % 32)) & 1 == 1 {
                acc = acc.add(&addend);
            }
            addend = addend.double();
        }
        acc
    }

    fn encode(&self) -> [u8; 32] {
        let zinv = finv(&self.z);
        let x = fmul(&self.x, &zinv);
        let y = fmul(&self.y, &zinv);
        let mut out = to_le(&y);
        if x[0] & 1 == 1 {
            out[31] |= 0x80;
        }
        out
    }

    /// Decode; `None` for anything that is not a canonical curve point.
    fn decode(bytes: &[u8; 32]) -> Option<Point> {
        let mut yb = *bytes;
        let sign = yb[31] >> 7;
        yb[31] &= 0x7f;
        let y = from_le(&yb);
        if !lt(&y, &P) {
            return None;
        }
        let y2 = fmul(&y, &y);
        let u = fsub(&y2, &fe(1));
        let v = fadd(&fmul(&from_le(&D_LE), &y2), &fe(1));
        let v3 = fmul(&fmul(&v, &v), &v);
        let v7 = fmul(&fmul(&v3, &v3), &v);
        let mut e = to_le(&P);
        e[0] -= 5;
        let exp = shr3(&e);
        let mut x = fmul(&fmul(&u, &v3), &fpow(&fmul(&u, &v7), &exp));
        let check = fmul(&v, &fmul(&x, &x));
        if check == u {
            // x² = u/v
        } else if check == fneg(&u) {
            x = fmul(&x, &from_le(&SQRT_M1_LE));
        } else {
            return None;
        }
        if is_zero(&x) && sign == 1 {
            return None;
        }
        if (x[0] & 1) as u8 != sign {
            x = fneg(&x);
        }
        Some(Point {
            x,
            y,
            z: fe(1),
            t: fmul(&x, &y),
        })
    }
}

fn shr3(b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = if i + 1 < 32 { b[i + 1] << 5 } else { 0 };
        out[i] = (b[i] >> 3) | hi;
    }
    out
}

// ---------------------------------------------------------------- SHA-512 ---

const K512: [u64; 80] = [
    0x428a2f98d728ae22,
    0x7137449123ef65cd,
    0xb5c0fbcfec4d3b2f,
    0xe9b5dba58189dbbc,
    0x3956c25bf348b538,
    0x59f111f1b605d019,
    0x923f82a4af194f9b,
    0xab1c5ed5da6d8118,
    0xd807aa98a3030242,
    0x12835b0145706fbe,
    0x243185be4ee4b28c,
    0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,
    0x80deb1fe3b1696b1,
    0x9bdc06a725c71235,
    0xc19bf174cf692694,
    0xe49b69c19ef14ad2,
    0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5,
    0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,
    0x4a7484aa6ea6e483,
    0x5cb0a9dcbd41fbd4,
    0x76f988da831153b5,
    0x983e5152ee66dfab,
    0xa831c66d2db43210,
    0xb00327c898fb213f,
    0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,
    0xd5a79147930aa725,
    0x06ca6351e003826f,
    0x142929670a0e6e70,
    0x27b70a8546d22ffc,
    0x2e1b21385c26c926,
    0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df,
    0x650a73548baf63de,
    0x766a0abb3c77b2a8,
    0x81c2c92e47edaee6,
    0x92722c851482353b,
    0xa2bfe8a14cf10364,
    0xa81a664bbc423001,
    0xc24b8b70d0f89791,
    0xc76c51a30654be30,
    0xd192e819d6ef5218,
    0xd69906245565a910,
    0xf40e35855771202a,
    0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,
    0x1e376c085141ab53,
    0x2748774cdf8eeb99,
    0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,
    0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,
    0x78a5636f43172f60,
    0x84c87814a1f0ab72,
    0x8cc702081a6439ec,
    0x90befffa23631e28,
    0xa4506cebde82bde9,
    0xbef9a3f7b2c67915,
    0xc67178f2e372532b,
    0xca273eceea26619c,
    0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e,
    0xf57d4f7fee6ed178,
    0x06f067aa72176fba,
    0x0a637dc5a2c898a6,
    0x113f9804bef90dae,
    0x1b710b35131c471b,
    0x28db77f523047d84,
    0x32caab7b40c72493,
    0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec,
    0x6c44198c4a475817,
];

const H512: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// SHA-512 of a byte string.
pub fn sha512(data: &[u8]) -> [u8; 64] {
    let mut h = H512;
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u128) * 8;
    msg.push(0x80);
    while msg.len() % 128 != 112 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks(128) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&chunk[8 * i..8 * i + 8]);
            w[i] = u64::from_be_bytes(b);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..80 {
            let s1 = v[4].rotate_right(14) ^ v[4].rotate_right(18) ^ v[4].rotate_right(41);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7]
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K512[i])
                .wrapping_add(w[i]);
            let s0 = v[0].rotate_right(28) ^ v[0].rotate_right(34) ^ v[0].rotate_right(39);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v[7] = v[6];
            v[6] = v[5];
            v[5] = v[4];
            v[4] = v[3].wrapping_add(t1);
            v[3] = v[2];
            v[2] = v[1];
            v[1] = v[0];
            v[0] = t1.wrapping_add(t2);
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    let mut out = [0u8; 64];
    for i in 0..8 {
        out[8 * i..8 * i + 8].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

// --------------------------------------------------------------- signing ----

/// A 32-byte public key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey(pub [u8; 32]);

/// A 32-byte secret seed.
#[derive(Clone, Copy)]
pub struct SecretKey(pub [u8; 32]);

/// A 64-byte signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature(pub [u8; 64]);

impl PublicKey {
    pub fn hex(&self) -> String {
        hex(&self.0)
    }
}

impl SecretKey {
    pub fn public_key(&self) -> PublicKey {
        let h = sha512(&self.0);
        let a = clamp(&h[0..32]);
        let p = Point::base().scalarmult(&a);
        PublicKey(p.encode())
    }

    /// Sign `msg` (the caller applies `DOMAIN_SIG` itself).
    pub fn sign(&self, msg: &[u8]) -> Signature {
        let h = sha512(&self.0);
        let a = clamp(&h[0..32]);
        let prefix = &h[32..64];
        let pk = Point::base().scalarmult(&a).encode();
        let mut rbuf = Vec::with_capacity(32 + msg.len());
        rbuf.extend_from_slice(prefix);
        rbuf.extend_from_slice(msg);
        let r = reduce_digest(&sha512(&rbuf));
        let rp = Point::base().scalarmult(&r).encode();
        let mut kbuf = Vec::with_capacity(64 + msg.len());
        kbuf.extend_from_slice(&rp);
        kbuf.extend_from_slice(&pk);
        kbuf.extend_from_slice(msg);
        let k = reduce_digest(&sha512(&kbuf));
        let s = reduce(&add(&r, &reduce_wide(&mul_wide(&k, &a), &L)), &L);
        let mut sig = [0u8; 64];
        sig[0..32].copy_from_slice(&rp);
        sig[32..64].copy_from_slice(&to_le(&s));
        Signature(sig)
    }
}

impl Signature {
    pub fn hex(&self) -> String {
        hex(&self.0)
    }
}

/// A 512-bit little-endian digest reduced mod L, as RFC 8032 requires for both the
/// nonce `r` and the challenge `k`.
fn reduce_digest(d: &[u8; 64]) -> U256 {
    let mut w = [0u32; 16];
    for i in 0..16 {
        w[i] = u32::from_le_bytes([d[4 * i], d[4 * i + 1], d[4 * i + 2], d[4 * i + 3]]);
    }
    reduce_wide(&w, &L)
}

fn clamp(h: &[u8]) -> U256 {
    let mut a = [0u8; 32];
    a.copy_from_slice(h);
    a[0] &= 248;
    a[31] &= 127;
    a[31] |= 64;
    from_le(&a)
}

/// Verify `sig` over `msg`. Malformed keys, non-canonical scalars and points off
/// the curve are all rejected.
pub fn verify(pk: &PublicKey, msg: &[u8], sig: &Signature) -> bool {
    let s_bytes = {
        let mut b = [0u8; 32];
        b.copy_from_slice(&sig.0[32..64]);
        b
    };
    let s = from_le(&s_bytes);
    if !lt(&s, &L) {
        return false;
    }
    let Some(a) = Point::decode(&pk.0) else {
        return false;
    };
    let mut r_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&sig.0[0..32]);
    if Point::decode(&r_bytes).is_none() {
        return false;
    }
    let mut kbuf = Vec::with_capacity(64 + msg.len());
    kbuf.extend_from_slice(&r_bytes);
    kbuf.extend_from_slice(&pk.0);
    kbuf.extend_from_slice(msg);
    let k = reduce_digest(&sha512(&kbuf));
    // [S]B − [k]A must encode to R.
    let sb = Point::base().scalarmult(&s);
    let ka = a.scalarmult(&k);
    let check = sb.add(&Point {
        x: fneg(&ka.x),
        y: ka.y,
        z: ka.z,
        t: fneg(&ka.t),
    });
    check.encode() == r_bytes
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::hex::decode;

    fn seed(hex_s: &str) -> SecretKey {
        let v = decode(hex_s).expect("hex");
        let mut b = [0u8; 32];
        b.copy_from_slice(&v);
        SecretKey(b)
    }

    #[test]
    fn sha512_matches_the_known_vectors() {
        let d = sha512(b"abc");
        assert_eq!(
            hex(&d),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
                .replace(' ', "")
        );
        assert_eq!(
            hex(&sha512(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
                .replace(' ', "")
        );
    }

    #[test]
    fn point_arithmetic_matches_the_reference() {
        let b = Point::base();
        assert_eq!(
            hex(&b.encode()),
            "5866666666666666666666666666666666666666666666666666666666666666"
        );
        assert_eq!(
            hex(&b.double().encode()),
            "c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022"
        );
        let three = b.double().add(&b);
        assert_eq!(
            hex(&three.encode()),
            "d4b4f5784868c3020403246717ec169ff79e26608ea126a1ab69ee77d1b16712"
        );
        let mut eight = b;
        for _ in 0..3 {
            eight = eight.double();
        }
        assert_eq!(
            hex(&eight.encode()),
            "b4b937fca95b2f1e93e41e62fc3c78818ff38a66096fad6e7973e5c90006d321"
        );
        // Decoding round-trips.
        let enc = b.double().encode();
        assert_eq!(Point::decode(&enc).expect("decode").encode(), enc);
    }

    #[test]
    fn rfc8032_test_vector_1() {
        let sk = seed("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
        let pk = sk.public_key();
        assert_eq!(
            pk.hex(),
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        );
        let sig = sk.sign(b"");
        assert_eq!(
            sig.hex(),
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
             5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
                .replace(' ', "")
        );
        assert!(verify(&pk, b"", &sig));
    }

    #[test]
    fn rfc8032_test_vector_2() {
        let sk = seed("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb");
        let pk = sk.public_key();
        assert_eq!(
            pk.hex(),
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
        );
        let sig = sk.sign(&[0x72]);
        assert_eq!(
            sig.hex(),
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\
             085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
                .replace(' ', "")
        );
        assert!(verify(&pk, &[0x72], &sig));
    }

    #[test]
    fn a_tampered_message_is_refused() {
        let sk = seed("0101010101010101010101010101010101010101010101010101010101010101");
        let pk = sk.public_key();
        let sig = sk.sign(b"payload");
        assert!(verify(&pk, b"payload", &sig));
        assert!(!verify(&pk, b"payloae", &sig));
    }

    #[test]
    fn a_non_canonical_scalar_is_refused() {
        let sk = seed("0202020202020202020202020202020202020202020202020202020202020202");
        let pk = sk.public_key();
        let mut sig = sk.sign(b"x");
        sig.0[32..64].copy_from_slice(&to_le(&L));
        assert!(!verify(&pk, b"x", &sig));
    }

    #[test]
    fn a_bad_point_is_refused_without_panicking() {
        let pk = PublicKey([0xff; 32]);
        let sig = Signature([0xab; 64]);
        assert!(!verify(&pk, b"x", &sig));
        assert!(!verify(&PublicKey([0; 32]), b"x", &sig));
    }
}
