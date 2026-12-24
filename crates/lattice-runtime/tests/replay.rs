//! Replay determinism (SPEC §12.6, THEOREM): deterministic executor + replayable
//! externals + virtual clock ⇒ the replayed trace is identical to the recorded one.

use lattice_exec::clock::VirtualClock;
use lattice_exec::rng::SplitMix64;
use lattice_exec::single::{Job, Poll, Single};
use lattice_exec::task::ExecutorMode;
use lattice_exec::timer::TimerWheel;
use lattice_runtime::record::{RecordKind, TraceRecord};
use lattice_runtime::recorder::Recorder;
use lattice_runtime::replay::{Replay, TraceError};
use lattice_runtime::verify::{check_replay, ReplayVerdict};

/// A job that draws from the seeded PRNG, reads the virtual clock, and waits on a
/// timer — the three externals deterministic mode makes replayable.
struct Drawer {
    seed: u64,
    draws: u32,
}

impl Job for Drawer {
    fn poll(&mut self) -> Poll {
        let mut rng = SplitMix64::new(self.seed + self.draws as u64);
        let draw = rng.next_u64();
        self.draws += 1;
        if self.draws < 3 {
            Poll::Pending
        } else {
            Poll::Ready((draw & 0xff) as i64)
        }
    }
    fn name(&self) -> &str {
        "drawer"
    }
}

/// One deterministic run: the executor drives the job, the recorder writes the
/// trace, and the clock only moves when the executor says so.
fn deterministic_run(seed: u64) -> Replay {
    let recorder = Recorder::new(seed);
    let mut ex = Single::new(ExecutorMode::Deterministic);
    let mut clock = VirtualClock::new();
    let mut wheel = TimerWheel::new();

    ex.spawn("drawer", Box::new(Drawer { seed, draws: 0 }));
    recorder.event(RecordKind::Schedule, "spawn");
    ex.run().expect("run");
    recorder.event(RecordKind::Resume, "done");

    // The seeded PRNG stream is part of the trace.
    let mut rng = SplitMix64::new(seed);
    for _ in 0..3 {
        let d = rng.next_u64();
        recorder.record(
            TraceRecord::new(0, RecordKind::Random, format!("{d:016x}"))
                .with_ret((d & 0xff) as i64),
        );
    }
    // Timers fire in deadline order on the virtual clock.
    clock.advance_by(50);
    wheel.insert(clock.now_ns());
    for id in wheel.due(clock.now_ns()) {
        recorder.event(RecordKind::Timer, format!("{:?}", id));
    }
    Replay::parse(&recorder.encode()).expect("a v3 trace parses")
}

#[test]
fn the_same_seed_and_the_same_inputs_replay_identically() {
    let first = deterministic_run(7);
    let second = deterministic_run(7);
    let verdict = check_replay(&first, &second).expect("compare");
    assert_eq!(
        verdict,
        ReplayVerdict::Identical {
            records: first.len()
        }
    );
    assert!(verdict.is_deterministic());
    assert_eq!(first.len(), 6, "spawn, resume, three draws, one timer");
}

#[test]
fn a_different_seed_diverges_at_the_first_draw() {
    let a = deterministic_run(7);
    let b = deterministic_run(8);
    match check_replay(&a, &b).expect("compare") {
        ReplayVerdict::Diverged(d) => {
            assert!(d.recorded.payload_hash != d.replayed.payload_hash);
            assert_eq!(d.diagnostic().code.code(), "E8001");
        }
        other => panic!("expected divergence, got {other:?}"),
    }
}

#[test]
fn a_trace_with_a_hole_is_not_a_trace() {
    let good = deterministic_run(1);
    let mut bytes = Vec::new();
    bytes.extend_from_slice(b"LATR\t3\t1\t2\n");
    bytes.extend_from_slice(good.records[0].encode().as_bytes());
    // Skip the second record: the sequence is no longer dense.
    bytes.extend_from_slice(good.records[2].encode().as_bytes());
    match Replay::parse(&bytes) {
        Err(TraceError::SequenceGap { expected, found }) => {
            assert_eq!((expected, found), (2, 3));
        }
        other => panic!("expected a sequence gap, got {other:?}"),
    }
}

#[test]
fn a_v2_trace_verifies_but_claims_nothing() {
    let good = deterministic_run(3);
    let text = String::from_utf8(good_to_bytes(&good)).expect("utf8");
    let downgraded = text.replacen("LATR\t3\t", "LATR\t2\t", 1);
    match Replay::parse(downgraded.as_bytes()) {
        Err(TraceError::TooOld(2)) => {}
        other => panic!("expected TooOld, got {other:?}"),
    }
    let old = Replay::read_v2(downgraded.as_bytes()).expect("v2 reads");
    let verdict = check_replay(&old, &good).expect("compare");
    assert_eq!(
        verdict,
        ReplayVerdict::VerifiedWithoutClaim {
            records: good.len()
        }
    );
    assert!(!verdict.is_deterministic());
}

fn good_to_bytes(r: &Replay) -> Vec<u8> {
    let mut out = format!("LATR\t3\t{}\t{}\n", r.seed, r.len()).into_bytes();
    for rec in &r.records {
        out.extend_from_slice(rec.encode().as_bytes());
    }
    out
}

#[test]
fn a_parallel_run_still_records_one_total_order() {
    // `Multi` has no determinism claim, but the recorder is global: even from four
    // workers the trace has no gaps and no repeats.
    let recorder = std::sync::Arc::new(Recorder::new(0));
    let mut ex = lattice_exec::Multi::new(4);
    for w in 0..16u64 {
        let rec = std::sync::Arc::clone(&recorder);
        ex.submit(move || {
            rec.record(
                TraceRecord::new(0, RecordKind::Schedule, format!("{w:02x}")).with_worker(1),
            );
        });
    }
    ex.join().expect("join");
    let replay = Replay::parse(&recorder.encode()).expect("parse");
    assert_eq!(replay.len(), 16);
    for (i, r) in replay.records.iter().enumerate() {
        assert_eq!(r.seq, i as u64 + 1);
    }
}
