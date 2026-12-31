//! The scalar type names, once.
//!
//! Which names are floats was written out in eight places over five crates
//! (`matches!(name, "f16" | "bf16" | "f32" | "f64")`), so adding a fifth float
//! type — or dropping `bf16` — was eight edits and eight chances to miss one.
//! The classification lives here; the arms that *do* something different per
//! width (`f32`/`f64` arithmetic selection, for instance) keep their own match,
//! because those are decisions about the operation, not about the name.
//!
//! `cert_check` in `lattice-core` keeps its own `SCALARS` table on purpose: the
//! TCB re-checks certificates without the frontend (§13), so it may not depend
//! on a table that the frontend owns.

/// Every float type the language has, narrowest first.
pub const FLOATS: [&str; 4] = ["f16", "bf16", "f32", "f64"];

/// Is this type name a float?
pub fn is_float(name: &str) -> bool {
    FLOATS.contains(&name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::FloatTy;

    #[test]
    fn f16_rounding_is_binary16_not_an_f64_in_a_trench_coat() {
        // The largest finite, and the two neighbours of the overflow edge:
        // 65520 is the first magnitude that rounds to infinity.
        assert_eq!(FloatTy::F16.to_bits(65504.0), 0x7bff);
        assert_eq!(FloatTy::F16.round(65519.0), 65504.0);
        assert_eq!(FloatTy::F16.round(65520.0), f64::INFINITY);
        assert_eq!(FloatTy::F16.round(70000.0), f64::INFINITY);
        assert_eq!(FloatTy::F16.round(-70000.0), f64::NEG_INFINITY);
        // Subnormals: 2^-24 is the smallest; half of it ties to even zero,
        // one and a half of it ties to the even neighbour 2^-23.
        assert_eq!(FloatTy::F16.from_bits(1), 2f64.powi(-24));
        assert_eq!(FloatTy::F16.round(2f64.powi(-25)), 0.0);
        assert_eq!(FloatTy::F16.to_bits(2f64.powi(-25)), 0);
        assert_eq!(FloatTy::F16.round(3.0 * 2f64.powi(-25)), 2f64.powi(-23));
        assert_eq!(FloatTy::F16.from_bits(0x3c00), 1.0);
        assert_eq!(FloatTy::F16.from_bits(0x7bff), 65504.0);
        assert!(FloatTy::F16.round(f64::NAN).is_nan());
        assert_eq!(FloatTy::F16.round(-0.0).to_bits(), (-0.0f64).to_bits());
    }

    #[test]
    fn bf16_rounding_keeps_the_f32_exponent_range() {
        assert_eq!(FloatTy::BF16.from_bits(0x3fc0), 1.5);
        // Ties at 1.0 (ulp 2^-7): 1 + 2^-8 ties down to the even 1.0,
        // 1 + 3*2^-8 ties up to the even 1 + 2^-6.
        assert_eq!(FloatTy::BF16.to_bits(1.0 + 2f64.powi(-8)), 0x3f80);
        assert_eq!(FloatTy::BF16.to_bits(1.0 + 3.0 * 2f64.powi(-8)), 0x3f82);
        // The exponent is f32's: values no f16 can hold stay finite here,
        // and the largest f32 overflows the format to infinity.
        assert_eq!(FloatTy::BF16.round(70000.0), 70144.0);
        assert_eq!(FloatTy::BF16.round(f32::MAX as f64), f64::INFINITY);
        assert_eq!(FloatTy::BF16.from_bits(1), 2f64.powi(-133));
        assert!(FloatTy::BF16.round(f64::NAN).is_nan());
        assert_eq!(FloatTy::BF16.round(-0.0).to_bits(), (-0.0f64).to_bits());
    }

    #[test]
    fn f32_and_f64_rounding_are_the_casts_they_always_were() {
        assert_eq!(FloatTy::F32.round(0.1), 0.1f32 as f64);
        assert_eq!(FloatTy::F32.to_bits(1.5), 0x3fc0_0000);
        assert_eq!(FloatTy::F64.round(0.1), 0.1);
        assert_eq!(FloatTy::F64.to_bits(-0.0), 0x8000_0000_0000_0000);
    }

    #[test]
    fn int_to_narrow_float_rounds_once_from_the_integer() {
        // 2^64 - 1 is the largest u64; at the bf16 grid (ulp 2^57 there) it
        // rounds up to 2^64, at f16 it overflows the format entirely.
        assert_eq!(FloatTy::BF16.from_int(u64::MAX as i128), 2f64.powi(64));
        assert_eq!(FloatTy::F16.from_int(u64::MAX as i128), f64::INFINITY);
        assert_eq!(FloatTy::F16.from_int(-70000), f64::NEG_INFINITY);
        // Not exactly representable, not a tie: 16777217 = 2^24 + 1 is the
        // first integer f32 cannot hold; at f16's grid it is long past.
        assert_eq!(FloatTy::F32.from_int(16_777_217), 16_777_216.0);
        assert_eq!(FloatTy::BF16.from_int(16_777_217), 16_777_216.0);
        // Ties at the bf16 grid near 1 (ulp 2^-7): 1 + 2^-8 is not an
        // integer, so exercise the grid at 2^40 instead: midpoint between
        // 2^40 and 2^40 + 2^33 is 2^40 + 2^32, and it ties to even (down).
        let mid = (1i128 << 40) + (1i128 << 32);
        assert_eq!(FloatTy::BF16.from_int(mid), 2f64.powi(40));
        assert_eq!(
            FloatTy::BF16.from_int(mid + 1),
            2f64.powi(40) + 2f64.powi(33)
        );
        assert_eq!(FloatTy::F16.from_int(0), 0.0);
        assert_eq!(FloatTy::F64.from_int(-1), -1.0);
    }

    #[test]
    fn floats_are_classified() {
        for name in FLOATS {
            assert!(is_float(name), "{name}");
        }
        for name in ["u64", "i32", "bool", "char", "Decimal"] {
            assert!(!is_float(name), "{name}");
        }
    }
}
