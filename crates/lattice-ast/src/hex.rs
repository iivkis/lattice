//! Hex text, one implementation.
//!
//! Encoding appeared as `hash::hex`, `derive::hex_encode`, a private `hex` in
//! the package fetch cache and two `hex()` methods on the signature types;
//! decoding appeared as `hash::unhex` and `derive::hex_decode`. Five encoders
//! and two decoders for one representation is five chances to disagree, so the
//! conversion lives here and the callers own only their own policy — the derive
//! schema, for instance, keeps its input bound because that bound is about a
//! program constant, not about hex.

/// Lower-case hex text, two digits per byte.
pub fn encode(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

/// Parse hex text. `Err` carries the reason, because every caller reports one.
///
/// Accepts `0-9`, `a-f` and `A-F`; rejects odd length and any other byte.
pub fn decode(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) {
        return Err("hex text has an odd number of digits".into());
    }
    let mut out = Vec::with_capacity(text.len() / 2);
    for pair in text.as_bytes().as_chunks::<2>().0 {
        let hi = digit(pair[0])?;
        let lo = digit(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn digit(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("`{}` is not a hex digit", b as char)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips_and_rejects() {
        assert_eq!(encode(&[0x00, 0x0f, 0xff]), "000fff");
        assert_eq!(decode("000fff").unwrap(), vec![0x00, 0x0f, 0xff]);
        assert_eq!(decode("00FFff").unwrap(), vec![0x00, 0xff, 0xff]);
        assert!(decode("abc").is_err());
        assert!(decode("zz").is_err());
    }
}
