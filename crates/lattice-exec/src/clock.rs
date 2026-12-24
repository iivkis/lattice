//! Clocks. `VirtualClock` is the deterministic one: time only moves when the
//! executor says so, which is what makes replay a theorem rather than a hope
//! (§12.6).

/// A monotone virtual clock in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VirtualClock {
    now_ns: u64,
}

impl VirtualClock {
    pub fn new() -> VirtualClock {
        VirtualClock { now_ns: 0 }
    }
    pub fn now_ns(&self) -> u64 {
        self.now_ns
    }
    pub fn advance_to(&mut self, t: u64) {
        if t > self.now_ns {
            self.now_ns = t;
        }
    }
    pub fn advance_by(&mut self, d: u64) {
        self.now_ns = self.now_ns.saturating_add(d);
    }
}

/// The wall clock, used only in `Multi` mode. It is *not* replayable, which is
/// exactly why deterministic mode uses `VirtualClock`.
#[derive(Clone, Debug, Default)]
pub struct Clock16;

impl Clock16 {
    /// Milliseconds since the Unix epoch, or 0 when the platform cannot say.
    pub fn now_millis() -> u64 {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn virtual_time_only_moves_forward() {
        let mut c = VirtualClock::new();
        assert_eq!(c.now_ns(), 0);
        c.advance_to(100);
        c.advance_to(50);
        assert_eq!(c.now_ns(), 100, "time never goes backwards");
        c.advance_by(5);
        assert_eq!(c.now_ns(), 105);
    }

    #[test]
    fn wall_clock_is_available_but_not_used_for_determinism() {
        let t = Clock16::now_millis();
        assert!(
            t > 0,
            "the wall clock works; deterministic mode simply ignores it"
        );
    }
}
