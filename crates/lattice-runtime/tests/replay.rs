//! Replay determinism (SPEC §12.6, THEOREM): deterministic execution +
//! replayable externals + virtual clock ⇒ the replayed trace is identical
//! to the recorded one.

use lattice_runtime::record::{RecordKind, TraceRecord};
use lattice_runtime::recorder::Recorder;
use lattice_runtime::replay::{Replay, TraceError};
use lattice_runtime::verify::{check_replay, ReplayVerdict};

/// SplitMix64: the seeded stream deterministic mode draws from. Test-local
/// (the executor crate that used to own the PRNG is gone with the async
/// model, §4.6.3; the recorder only needs a reproducible sequence).
fn splitmix64(state: u64) -> u64 {
    let mut z = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// One deterministic run: a spawn, three seeded draws, one timer firing at
/// its deadline on the virtual clock, and completion — recorded in order.
fn deterministic_run(seed: u64) -> Replay {
    let recorder = Recorder::new(seed);
    recorder.event(RecordKind::Schedule, "spawn");

    // The seeded PRNG stream is part of the trace.
    let mut state = seed;
    for _ in 0..3 {
        state = splitmix64(state);
        let d = state;
        recorder.record(
            TraceRecord::new(0, RecordKind::Random, format!("{d:016x}"))
                .with_ret((d & 0xff) as i64),
        );
    }
    // The timer fires at its deadline (50 ns on the virtual clock).
    recorder.event(RecordKind::Timer, "50");
    recorder.event(RecordKind::Resume, "done");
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
    assert_eq!(first.len(), 6, "spawn, three draws, one timer, done");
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
    // Parallel recording has no determinism claim, but the recorder is
    // global: even from four workers the trace has no gaps and no repeats.
    let recorder = std::sync::Arc::new(Recorder::new(0));
    std::thread::scope(|scope| {
        for w in 0..4u64 {
            let rec = std::sync::Arc::clone(&recorder);
            scope.spawn(move || {
                for i in 0..4u64 {
                    rec.record(
                        TraceRecord::new(
                            0,
                            RecordKind::Schedule,
                            format!("{:02x}", w * 4 + i),
                        )
                        .with_worker((1 + w) as u32),
                    );
                }
            });
        }
    });
    let replay = Replay::parse(&recorder.encode()).expect("parse");
    assert_eq!(replay.len(), 16);
    for (i, r) in replay.records.iter().enumerate() {
        assert_eq!(r.seq, i as u64 + 1);
    }
}
