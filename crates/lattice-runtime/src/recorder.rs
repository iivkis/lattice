//! The recorder: one mutex, one global sequence (§12.6).
//!
//! A recorder that silently dropped a record would turn replay into a lie, so the
//! recorder either records or reports a closed trace; it never half-records.

use crate::record::{header, RecordKind, TraceRecord};
use std::sync::Mutex;

#[derive(Debug)]
struct State {
    records: Vec<TraceRecord>,
    next_seq: u64,
    closed: bool,
    worker: u32,
    seed: u64,
}

/// The run recorder.
pub struct Recorder {
    state: Mutex<State>,
}

impl Recorder {
    pub fn new(seed: u64) -> Recorder {
        Recorder {
            state: Mutex::new(State {
                records: Vec::new(),
                next_seq: 1,
                closed: false,
                worker: 0,
                seed,
            }),
        }
    }

    /// The seed this run was given; replay starts from it.
    pub fn seed(&self) -> u64 {
        self.state.lock().expect("recorder lock").seed
    }

    /// Which worker this recorder attributes events to (0 in deterministic mode).
    pub fn set_worker(&self, worker: u32) {
        self.state.lock().expect("recorder lock").worker = worker;
    }

    /// Record one event and return its global sequence number.
    pub fn record(&self, mut rec: TraceRecord) -> Option<u64> {
        let mut st = self.state.lock().expect("recorder lock");
        if st.closed {
            return None;
        }
        let seq = st.next_seq;
        st.next_seq += 1;
        rec.seq = seq;
        if rec.worker == 0 {
            rec.worker = st.worker;
        }
        st.records.push(rec);
        Some(seq)
    }

    /// Convenience: record a kind with a payload hash.
    pub fn event(&self, kind: RecordKind, payload_hash: impl Into<String>) -> Option<u64> {
        self.record(TraceRecord::new(0, kind, payload_hash))
    }

    pub fn len(&self) -> usize {
        self.state.lock().expect("recorder lock").records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// A snapshot of the records in order.
    pub fn records(&self) -> Vec<TraceRecord> {
        self.state.lock().expect("recorder lock").records.clone()
    }

    /// Close the trace: later records are refused.
    pub fn close(&self) {
        self.state.lock().expect("recorder lock").closed = true;
    }

    pub fn is_closed(&self) -> bool {
        self.state.lock().expect("recorder lock").closed
    }

    /// Encode the whole trace as a `.latr` v3 file.
    pub fn encode(&self) -> Vec<u8> {
        let st = self.state.lock().expect("recorder lock");
        let mut out = String::with_capacity(64 + st.records.len() * 48);
        out.push_str(&header(st.seed, st.records.len() as u64));
        for r in &st.records {
            out.push_str(&r.encode());
        }
        out.into_bytes()
    }
}

impl Default for Recorder {
    fn default() -> Self {
        Recorder::new(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn sequence_numbers_are_global_and_dense() {
        let r = Recorder::new(1);
        assert_eq!(r.event(RecordKind::Clock, "a"), Some(1));
        assert_eq!(r.event(RecordKind::Random, "b"), Some(2));
        assert_eq!(r.event(RecordKind::Lock, "c"), Some(3));
        let recs = r.records();
        assert_eq!(
            recs.iter().map(|x| x.seq).collect::<Vec<_>>(),
            vec![1, 2, 3]
        );
    }

    #[test]
    fn concurrent_recording_yields_a_total_order() {
        let r = Arc::new(Recorder::new(0));
        let mut handles = Vec::new();
        for w in 0..4u32 {
            let r = Arc::clone(&r);
            handles.push(std::thread::spawn(move || {
                for i in 0..50u32 {
                    r.record(
                        TraceRecord::new(0, RecordKind::Schedule, format!("{w}-{i}"))
                            .with_worker(w + 1),
                    );
                }
            }));
        }
        for h in handles {
            h.join().expect("worker");
        }
        let recs = r.records();
        assert_eq!(recs.len(), 200);
        for (i, rec) in recs.iter().enumerate() {
            assert_eq!(rec.seq, i as u64 + 1, "the order is total and gap-free");
        }
    }

    #[test]
    fn a_closed_trace_refuses_records() {
        let r = Recorder::new(0);
        r.event(RecordKind::Bind, "x");
        r.close();
        assert!(r.is_closed());
        assert_eq!(r.event(RecordKind::Bind, "y"), None);
        assert_eq!(r.len(), 1);
    }

    #[test]
    fn encoding_writes_a_v3_header() {
        let r = Recorder::new(5);
        r.event(RecordKind::Timer, "aa");
        let bytes = r.encode();
        let text = String::from_utf8(bytes).expect("utf8");
        assert!(text.starts_with("LATR\t3\t5\t1\n"));
        assert!(text.contains("timer"));
    }
}
