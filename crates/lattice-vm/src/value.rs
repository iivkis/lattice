//! Runtime values and IEEE-754 strictness (§11.1).
//!
//! Floating point is *strict*: no fast-math, and every NaN that leaves an
//! operation is canonicalised to the quiet NaN with the standard payload, so two
//! runs cannot disagree about the bits of a NaN.

/// Floating-point mode. `Strict` is the only mode the VM executes; `Fast` exists so
/// the conformance matrix can name both targets and the VM can say which one it
/// implements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FpMode {
    Strict,
    Fast,
}

/// The canonical quiet NaN payload.
pub const QNAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Canonicalise NaN bits: one quiet NaN, one bit pattern.
pub fn canonicalize_nan(bits: u64) -> u64 {
    let exp = (bits >> 52) & 0x7ff;
    let frac = bits & 0x000f_ffff_ffff_ffff;
    if exp == 0x7ff && frac != 0 {
        QNAN_BITS
    } else {
        bits
    }
}

/// A machine value.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Unit,
    Int(i128),
    Bool(bool),
    /// A float, stored as canonical bits so equality is bit equality.
    Float(u64),
    /// A pointer into the arena.
    Ptr(u32),
    /// A borrowed slice: where it starts and how many elements are live. The
    /// length travels with the value, so a view answers `.len()` itself instead
    /// of inheriting whatever the allocation happens to be (D-01.4).
    Slice {
        ptr: u32,
        len: u64,
        /// The bytes are text (`&str`) rather than raw bytes (`&[u8]`): the same
        /// layout, a different type (DEVIATIONS D-01.5).
        text: bool,
    },
    /// An aggregate.
    Agg(Vec<Value>),
    /// An owned or borrowed UTF-8 string. Keeping the bytes in the value is
    /// necessary for formatting and serialization; a length-only aggregate
    /// cannot implement those operations without inventing contents.
    Str(String),
    /// An owned or borrowed byte sequence.
    Bytes(Vec<u8>),
    /// A symbol (variant tag); compared by content.
    Sym(String),
    /// A constructed-but-unpolled async future (D-104 phase 1): the callee
    /// symbol and its captured arguments. Constructing it executes nothing;
    /// `future.poll` runs the body. `aggregate` mirrors the erased call
    /// flag: a multi-component output polls back as one `Agg`.
    Future {
        target: String,
        aggregate: bool,
        args: Vec<Value>,
    },
    /// An uninitialised slot (only ever observed by a check, never executed past).
    Poison,
}

impl Value {
    pub fn float(f: f64) -> Value {
        Value::Float(canonicalize_nan(f.to_bits()))
    }
    pub fn as_float(&self) -> Option<f64> {
        match self {
            Value::Float(b) => Some(f64::from_bits(canonicalize_nan(*b))),
            _ => None,
        }
    }
    pub fn as_int(&self) -> Option<i128> {
        match self {
            Value::Int(i) => Some(*i),
            Value::Bool(b) => Some(*b as i128),
            _ => None,
        }
    }
    pub fn is_poison(&self) -> bool {
        matches!(self, Value::Poison)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nans_are_canonicalised() {
        let noisy = Value::Float(0x7ff0_0000_0000_0001);
        assert_eq!(noisy.as_float().map(|f| f.to_bits()), Some(QNAN_BITS));
        let s_nan = canonicalize_nan(0x7ff0_0000_0000_0000 | 1);
        assert_eq!(s_nan, QNAN_BITS);
    }

    #[test]
    fn infinities_and_zeros_are_untouched() {
        assert_eq!(
            canonicalize_nan(0x7ff0_0000_0000_0000),
            0x7ff0_0000_0000_0000
        );
        assert_eq!(
            canonicalize_nan(0x8000_0000_0000_0000),
            0x8000_0000_0000_0000
        );
        assert_eq!(canonicalize_nan(0), 0);
    }

    #[test]
    fn float_values_compare_by_bits() {
        assert_eq!(Value::float(1.5), Value::float(1.5));
        assert_ne!(Value::float(0.0), Value::float(-0.0));
    }

    #[test]
    fn poison_is_recognisable() {
        assert!(Value::Poison.is_poison());
        assert!(!Value::Unit.is_poison());
    }
}
