//! `bit`: exact interval propagation and `BitInterval` certificate
//! construction (SPEC §6.3). Complete for the generated fragment (intervals,
//! masks, shifts, `clz/ctz/popcnt` bounds, `mid_half`); arbitrary 64-bit
//! tautologies reject with the residual goal.

use crate::counterexample::Reject;
use lattice_core::{BitCert, BitFact, BitRule, Constraint, Goal, Interval, ProofCert, VarRange};
use std::collections::BTreeMap;

/// Tighten declared ranges with single-variable hypotheses (`x <= k`, `x >= k`).
pub fn propagate(goal: &Goal) -> BTreeMap<String, Interval> {
    let mut ranges: BTreeMap<String, Interval> = BTreeMap::new();
    for (name, r) in &goal.ranges {
        ranges.insert(name.clone(), Interval { lo: r.lo, hi: r.hi });
    }
    // Two rounds are enough for the single-variable fragment; each round is
    // monotone (bounds only tighten) so the fixpoint is reached quickly.
    for _ in 0..2 {
        for h in &goal.hypotheses {
            refine_from_hypothesis(&mut ranges, h);
        }
    }
    ranges
}

fn refine_from_hypothesis(ranges: &mut BTreeMap<String, Interval>, h: &Constraint) {
    let (name, coeff) = match (h.expr.coeffs.len(), h.expr.coeffs.iter().next()) {
        (1, Some((n, c))) if *c != 0 => (n.clone(), *c),
        _ => return,
    };
    // coeff * x + constant <= 0
    let bound = -h.expr.constant;
    let e = ranges.entry(name).or_insert(Interval::top());
    if coeff > 0 {
        // x <= bound / coeff  (floor, since x is an integer)
        let hi = bound.div_euclid(coeff);
        e.hi = Some(e.hi.map_or(hi, |old| old.min(hi)));
    } else {
        // x >= bound / coeff (ceil)
        let lo = -(bound.div_euclid(coeff));
        e.lo = Some(e.lo.map_or(lo, |old| old.max(lo)));
    }
    if let (Some(lo), Some(hi)) = (e.lo, e.hi) {
        if lo > hi {
            // Empty range: leave it visible so callers can detect the conflict.
            e.hi = Some(lo.saturating_sub(1));
        }
    }
}

/// A `bit` obligation supplied by expansion: the variable and how it is derived.
#[derive(Clone, Debug, PartialEq)]
pub struct BitObligation {
    pub var: String,
    pub domain: BitDomain,
}

#[derive(Clone, Debug, PartialEq)]
pub enum BitDomain {
    /// Use the variable's declared/derived range.
    Range,
    Constant(i128),
    Shl {
        src: String,
        amount: u32,
    },
    Add {
        a: String,
        b: String,
    },
    Sub {
        a: String,
        b: String,
    },
    AndMask {
        src: String,
        bits: u32,
    },
    Truncate {
        src: String,
        bits: u32,
    },
    MidHalf {
        a: String,
        b: String,
    },
    BitLen {
        src: String,
    },
    Popcnt {
        src: String,
    },
}

/// Build a `BitInterval` certificate for `goal` from the obligation list.
pub fn prove_bit(goal: &Goal, obligations: &[BitObligation]) -> Result<ProofCert, Reject> {
    let mut ranges = propagate(goal);
    let mut facts: Vec<BitFact> = Vec::new();
    for ob in obligations {
        let (rule, iv) = match &ob.domain {
            BitDomain::Range => {
                let iv = *ranges.get(&ob.var).ok_or_else(|| {
                    Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("no range fact for `{}`", ob.var),
                    )
                })?;
                (BitRule::VarRange, iv)
            }
            BitDomain::Constant(c) => (BitRule::Constant(*c), Interval::exact(*c)),
            BitDomain::Shl { src, amount } => {
                let base = *ranges.get(src).ok_or_else(|| missing(src))?;
                let shift = 1i128
                    .checked_shl(*amount)
                    .ok_or_else(|| Reject::new("E2002", "UNPROVABLE", "shift too wide"))?;
                let iv = base.mul_const(shift);
                (
                    BitRule::Shl {
                        src: src.clone(),
                        amount: *amount,
                    },
                    iv,
                )
            }
            BitDomain::Add { a, b } => {
                let iv = ranges
                    .get(a)
                    .ok_or_else(|| missing(a))?
                    .add(*ranges.get(b).ok_or_else(|| missing(b))?);
                (
                    BitRule::Add {
                        a: a.clone(),
                        b: b.clone(),
                    },
                    iv,
                )
            }
            BitDomain::Sub { a, b } => {
                let iv = ranges
                    .get(a)
                    .ok_or_else(|| missing(a))?
                    .add(ranges.get(b).ok_or_else(|| missing(b))?.mul_const(-1));
                (
                    BitRule::Sub {
                        a: a.clone(),
                        b: b.clone(),
                    },
                    iv,
                )
            }
            BitDomain::AndMask { src, bits } => {
                let source = *ranges.get(src).ok_or_else(|| missing(src))?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("mask over possibly negative `{src}`"),
                    ));
                }
                let iv = Interval {
                    lo: Some(0),
                    hi: Some((1i128 << (*bits).min(62)) - 1),
                };
                (
                    BitRule::AndMask {
                        src: src.clone(),
                        bits: *bits,
                    },
                    iv,
                )
            }
            BitDomain::Truncate { src, bits } => {
                let source = *ranges.get(src).ok_or_else(|| missing(src))?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("truncation of possibly negative `{src}`"),
                    ));
                }
                let iv = Interval {
                    lo: Some(0),
                    hi: Some((1i128 << (*bits).min(62)) - 1),
                };
                (
                    BitRule::Truncate {
                        src: src.clone(),
                        bits: *bits,
                    },
                    iv,
                )
            }
            BitDomain::MidHalf { a, b } => {
                let ia = *ranges.get(a).ok_or_else(|| missing(a))?;
                let ib = *ranges.get(b).ok_or_else(|| missing(b))?;
                let iv = Interval {
                    lo: ia.lo,
                    hi: ib.hi,
                };
                (
                    BitRule::MidHalf {
                        a: a.clone(),
                        b: b.clone(),
                    },
                    iv,
                )
            }
            BitDomain::BitLen { src } => {
                let source = *ranges.get(src).ok_or_else(|| missing(src))?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("bitlen of possibly negative `{src}`"),
                    ));
                }
                let hi = source.hi.map(|h| {
                    if h <= 0 {
                        0
                    } else {
                        128 - h.leading_zeros() as i128
                    }
                });
                let iv = Interval {
                    lo: Some(0),
                    hi: hi.or(Some(127)),
                };
                (BitRule::BitLen { src: src.clone() }, iv)
            }
            BitDomain::Popcnt { src } => {
                let source = *ranges.get(src).ok_or_else(|| missing(src))?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("popcnt of possibly negative `{src}`"),
                    ));
                }
                let _ = source;
                (
                    BitRule::Popcnt { src: src.clone() },
                    Interval {
                        lo: Some(0),
                        hi: Some(64),
                    },
                )
            }
        };
        ranges.insert(ob.var.clone(), iv);
        facts.push(BitFact {
            target: ob.var.clone(),
            interval: iv,
            rule,
        });
    }
    let cert = ProofCert::BitInterval(BitCert { facts });
    match lattice_core::check_proof(goal, &cert, &lattice_core::LemmaTable::default()) {
        Ok(()) => Ok(cert),
        Err(e) => Err(Reject::new(
            "E2002",
            "CERT_INTERNAL",
            format!("interval certificate rejected by the TCB: {e}"),
        )
        .with_residual(goal.statement.clone())),
    }
}

fn missing(name: &str) -> Reject {
    Reject::new(
        "E2002",
        "UNPROVABLE",
        format!("no interval fact for `{name}`"),
    )
}

/// The interval implied for a single linear form by the propagated ranges.
pub fn eval_interval(goal: &Goal) -> Option<Interval> {
    let ranges = propagate(goal);
    let mut acc = Interval::exact(goal.conclusion.expr.constant);
    for (v, c) in &goal.conclusion.expr.coeffs {
        let iv = *ranges.get(v)?;
        acc = acc.add(iv.mul_const(*c));
    }
    Some(acc)
}

/// Ranges to `VarRange` for the TCB.
pub fn to_varrange(map: &BTreeMap<String, Interval>) -> BTreeMap<String, VarRange> {
    map.iter()
        .map(|(k, v)| {
            (
                k.clone(),
                VarRange {
                    lo: v.lo,
                    hi: v.hi,
                    integer: true,
                },
            )
        })
        .collect()
}

/// Shorthand used by expansion when it only knows a variable's domain.
pub fn single_obligation(var: &str) -> BitObligation {
    BitObligation {
        var: var.to_string(),
        domain: BitDomain::Range,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::{check_proof, LemmaTable, LinExpr};

    #[test]
    fn propagates_single_variable_bounds() {
        let goal = Goal::new("0 <= i < 8")
            .assume(LinExpr::var("i").sub(&LinExpr::constant(7)), "i<=7")
            .assume(LinExpr::var("i").neg(), "i>=0");
        let ranges = propagate(&goal);
        let iv = ranges["i"];
        assert_eq!(iv.lo, Some(0));
        assert_eq!(iv.hi, Some(7));
    }

    #[test]
    fn proves_mask_bound() {
        let goal = Goal::new("x & 0xFF <= 255")
            .with_range(
                "x",
                VarRange {
                    lo: Some(0),
                    hi: Some(65535),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("m").sub(&LinExpr::constant(255)));
        let obs = vec![
            single_obligation("x"),
            BitObligation {
                var: "m".into(),
                domain: BitDomain::AndMask {
                    src: "x".into(),
                    bits: 8,
                },
            },
        ];
        let cert = prove_bit(&goal, &obs).expect("mask bound");
        check_proof(&goal, &cert, &LemmaTable::default()).expect("re-check");
    }

    #[test]
    fn shift_doubles_range() {
        let goal = Goal::new("s << 3 <= 56")
            .with_range(
                "x",
                VarRange {
                    lo: Some(0),
                    hi: Some(7),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("s").sub(&LinExpr::constant(56)));
        let obs = vec![BitObligation {
            var: "s".into(),
            domain: BitDomain::Shl {
                src: "x".into(),
                amount: 3,
            },
        }];
        let cert = prove_bit(&goal, &obs).expect("shift bound");
        check_proof(&goal, &cert, &LemmaTable::default()).expect("re-check");
    }

    #[test]
    fn rejects_mask_over_negative() {
        let goal = Goal::new("mask").with_range(
            "x",
            VarRange {
                lo: Some(-5),
                hi: Some(5),
                integer: true,
            },
        );
        let obs = vec![BitObligation {
            var: "m".into(),
            domain: BitDomain::AndMask {
                src: "x".into(),
                bits: 8,
            },
        }];
        assert!(prove_bit(&goal, &obs).is_err());
    }
}
