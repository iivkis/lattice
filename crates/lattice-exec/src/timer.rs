//! The timer wheel: deterministic ordering by (deadline, insertion order) over the
//! virtual clock (§12.6).

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TimerId(pub u64);

/// Deadlines in the virtual clock's units (nanoseconds).
#[derive(Clone, Debug, Default)]
pub struct TimerWheel {
    /// (deadline, insertion sequence) → timer id, so equal deadlines fire FIFO.
    timers: BTreeMap<(u64, u64), TimerId>,
    next_seq: u64,
    next_id: u64,
}

impl TimerWheel {
    pub fn new() -> TimerWheel {
        TimerWheel::default()
    }

    /// Schedule `id` to fire at `deadline` (absolute, virtual time).
    pub fn insert(&mut self, deadline: u64) -> TimerId {
        let id = TimerId(self.next_id);
        self.next_id += 1;
        self.timers.insert((deadline, self.next_seq), id);
        self.next_seq += 1;
        id
    }

    pub fn len(&self) -> usize {
        self.timers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.timers.is_empty()
    }

    /// The next deadline, if any.
    pub fn next_deadline(&self) -> Option<u64> {
        self.timers.keys().next().map(|(d, _)| *d)
    }

    /// All timers due at `now`, in deadline-then-insertion order.
    pub fn due(&mut self, now: u64) -> Vec<TimerId> {
        let mut due = Vec::new();
        while let Some(&(deadline, _)) = self.timers.keys().next() {
            if deadline > now {
                break;
            }
            if let Some((_, id)) = self.timers.pop_first() {
                due.push(id);
            }
        }
        due
    }

    /// Advance the wheel to the next deadline and return the timers that fire.
    pub fn tick(&mut self, now: &mut u64) -> Vec<TimerId> {
        let Some(next) = self.next_deadline() else {
            return Vec::new();
        };
        if next > *now {
            *now = next;
        }
        self.due(*now)
    }

    pub fn cancel(&mut self, id: TimerId) -> bool {
        let key = self.timers.iter().find(|(_, v)| **v == id).map(|(k, _)| *k);
        match key {
            Some(k) => {
                self.timers.remove(&k);
                true
            }
            None => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timers_fire_in_deadline_order() {
        let mut w = TimerWheel::new();
        let late = w.insert(30);
        let early = w.insert(10);
        assert!(w.due(0).is_empty(), "nothing is due before 10");
        let mut now = 0;
        assert_eq!(w.tick(&mut now), vec![early]);
        assert_eq!(now, 10, "the virtual clock jumps to the deadline");
        assert_eq!(w.tick(&mut now), vec![late]);
        assert_eq!(now, 30);
        assert!(w.is_empty());
    }

    #[test]
    fn equal_deadlines_fire_in_insertion_order() {
        let mut w = TimerWheel::new();
        let a = w.insert(5);
        let b = w.insert(5);
        assert_eq!(w.due(5), vec![a, b]);
    }

    #[test]
    fn cancelled_timers_do_not_fire() {
        let mut w = TimerWheel::new();
        let a = w.insert(1);
        let b = w.insert(2);
        assert!(w.cancel(a));
        assert!(!w.cancel(a));
        assert_eq!(w.due(2), vec![b]);
    }
}
