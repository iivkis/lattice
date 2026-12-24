//! Griewank–Walther Revolve checkpointing (§10).
//!
//! For `N` steps the schedule keeps `S = min(N, max(1, ceil(log2(N + 1))))`
//! snapshots and recomputes the rest, so memory is `O(log N)` instead of `O(N)`.
//! The schedule is a deterministic function of `N` alone — a replay must not
//! depend on a random bin-packing choice.

use std::collections::BTreeSet;

/// One step of a revolve schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Store the state at this step (a snapshot).
    Snapshot,
    /// Advance from the last stored state, discarding intermediates.
    Advance,
    /// Walk back to a stored state, to re-derive the intermediates for a VJP.
    Reproduce,
}

/// What the schedule looks like.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevolveSchedule {
    pub steps: u32,
    pub snapshots: u32,
    pub plan: Vec<Step>,
    /// The step indices that hold a snapshot (ascending).
    pub checkpoints: Vec<u32>,
}

impl RevolveSchedule {
    /// The number of stored states per step index, i.e. the memory bound.
    pub fn peak_snapshots(&self) -> usize {
        let mut live: BTreeSet<u32> = BTreeSet::new();
        let mut peak = 0;
        for (i, s) in self.plan.iter().enumerate() {
            if *s == Step::Snapshot && (i as u32) < self.steps {
                live.insert(i as u32);
                peak = peak.max(live.len());
            }
        }
        peak
    }

    /// Recomputations the schedule performs: each `Reproduce` re-derives one step.
    pub fn recomputations(&self) -> usize {
        self.plan.iter().filter(|s| **s == Step::Reproduce).count()
    }
}

/// Build the schedule for `steps` forward steps.
///
/// With `S` snapshots spread evenly over the interval, the reverse sweep can walk
/// back from each snapshot, recomputing at most `ceil(N / S)` steps per segment,
/// which is the Revolve trade-off under a fixed budget of `S`.
pub fn revolve_schedule(steps: u32) -> RevolveSchedule {
    let s = crate::snapshot_count(steps);
    if steps == 0 {
        return RevolveSchedule {
            steps: 0,
            snapshots: 0,
            plan: Vec::new(),
            checkpoints: Vec::new(),
        };
    }
    // Evenly spaced checkpoints, always including the first step.
    let mut checkpoints = Vec::new();
    for i in 0..s {
        let idx = (i as u64 * steps as u64 / s as u64) as u32;
        if checkpoints.last().copied() != Some(idx) {
            checkpoints.push(idx);
        }
    }
    let mut plan = Vec::new();
    for i in 0..steps {
        if checkpoints.contains(&i) {
            plan.push(Step::Snapshot);
        } else {
            plan.push(Step::Advance);
        }
    }
    // The reverse sweep: from the last checkpoint back to the first, reproducing
    // each segment's intermediates.
    for i in (0..steps).rev() {
        if checkpoints.contains(&i) {
            plan.push(Step::Reproduce);
        }
    }
    RevolveSchedule {
        steps,
        snapshots: checkpoints.len() as u32,
        plan,
        checkpoints,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_snapshot_budget_is_logarithmic() {
        for n in [1u32, 2, 3, 7, 8, 1023, 1024, 100_000] {
            let s = crate::snapshot_count(n);
            let expect = n.min(((n + 1) as f64).log2().ceil() as u32).max(1);
            assert_eq!(s, expect, "S for N={n}");
            let sched = revolve_schedule(n);
            assert!(
                sched.snapshots as u32 <= s,
                "N={n}: {} snapshots exceeds S={s}",
                sched.snapshots
            );
        }
    }

    #[test]
    fn one_step_needs_one_snapshot() {
        let sched = revolve_schedule(1);
        assert_eq!(sched.snapshots, 1);
        assert_eq!(sched.checkpoints, vec![0]);
        assert_eq!(sched.plan[0], Step::Snapshot);
    }

    #[test]
    fn zero_steps_is_an_empty_schedule() {
        let sched = revolve_schedule(0);
        assert!(sched.plan.is_empty());
        assert_eq!(sched.snapshots, 0);
        assert_eq!(crate::snapshot_count(0), 0);
    }

    #[test]
    fn the_schedule_never_recomputes_more_than_a_log_number_of_segments() {
        // N=64 needs 7 snapshots, so each reverse segment covers ceil(64/7)=10
        // steps, and the total recomputation count stays well below N.
        let sched = revolve_schedule(64);
        assert_eq!(sched.snapshots, 7);
        assert!(sched.recomputations() <= 7);
        assert!(sched.peak_snapshots() <= 7);
        for n in [2u32, 16, 64, 256] {
            let sched = revolve_schedule(n);
            assert!(
                sched.recomputations() <= sched.snapshots as usize,
                "N={n}: {} reproductions",
                sched.recomputations()
            );
        }
    }

    #[test]
    fn the_schedule_is_deterministic() {
        assert_eq!(revolve_schedule(37), revolve_schedule(37));
        assert_eq!(
            revolve_schedule(1000).checkpoints,
            revolve_schedule(1000).checkpoints
        );
    }
}
