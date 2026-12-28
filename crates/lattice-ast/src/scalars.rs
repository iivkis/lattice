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
