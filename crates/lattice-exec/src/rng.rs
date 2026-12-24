//! The seeded PRNG of deterministic mode (§12.6). SplitMix64: tiny, seedable and
//! identical on every platform, which is what replay needs.

/// SplitMix64.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitMix64 {
    state: u64,
    seed: u64,
    draws: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> SplitMix64 {
        SplitMix64 {
            state: seed,
            seed,
            draws: 0,
        }
    }
    pub fn seed(&self) -> u64 {
        self.seed
    }
    pub fn draws(&self) -> u64 {
        self.draws
    }
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        self.draws += 1;
        z ^ (z >> 31)
    }
    /// Uniform-ish below `n` (0 when `n == 0`), by Lemire's multiply-shift.
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            return 0;
        }
        ((self.next_u64() as u128 * n as u128) >> 64) as u64
    }
    /// The replay-side check: the same seed replays the same draws.
    pub fn replay_check(&mut self, expected: &[u64]) -> bool {
        expected.iter().all(|e| self.next_u64() == *e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_same_seed_replays_the_same_stream() {
        let mut a = SplitMix64::new(42);
        let mut b = SplitMix64::new(42);
        let xs: Vec<u64> = (0..16).map(|_| a.next_u64()).collect();
        assert!(b.replay_check(&xs));
    }

    #[test]
    fn different_seeds_diverge() {
        let mut a = SplitMix64::new(1);
        let mut b = SplitMix64::new(2);
        assert_ne!(a.next_u64(), b.next_u64());
    }

    #[test]
    fn bounds_are_respected() {
        let mut r = SplitMix64::new(7);
        for _ in 0..1000 {
            assert!(r.below(10) < 10);
        }
        assert_eq!(r.below(0), 0);
    }

    #[test]
    fn draws_are_counted_for_the_record() {
        let mut r = SplitMix64::new(0);
        r.next_u64();
        r.next_u64();
        assert_eq!(r.draws(), 2);
        assert_eq!(r.seed(), 0);
    }
}
