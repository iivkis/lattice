//! One trace record (§12.6).
//!
//! Fields, in wire order: `seq, cap, worker, kind, payload_hash, ret, out_bufs,
//! synthetic_handle_id`. `seq` is global to the whole run, not per worker: a
//! replay needs one total order to compare against.

use crate::{LATR_MAGIC, LATR_VERSION};

/// What happened.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RecordKind {
    /// A bind call across the C boundary.
    Bind,
    /// A capability check.
    CapCheck,
    /// A task was scheduled.
    Schedule,
    /// A task was resumed.
    Resume,
    /// A clock read.
    Clock,
    /// A PRNG draw.
    Random,
    /// A mutex acquisition.
    Lock,
    /// A channel operation.
    Channel,
    /// A timer fired.
    Timer,
    /// An allocation.
    Alloc,
}

impl RecordKind {
    pub fn tag(self) -> &'static str {
        match self {
            RecordKind::Bind => "bind",
            RecordKind::CapCheck => "cap",
            RecordKind::Schedule => "schedule",
            RecordKind::Resume => "resume",
            RecordKind::Clock => "clock",
            RecordKind::Random => "random",
            RecordKind::Lock => "lock",
            RecordKind::Channel => "chan",
            RecordKind::Timer => "timer",
            RecordKind::Alloc => "alloc",
        }
    }
    fn from_tag(t: &str) -> Option<RecordKind> {
        Some(match t {
            "bind" => RecordKind::Bind,
            "cap" => RecordKind::CapCheck,
            "schedule" => RecordKind::Schedule,
            "resume" => RecordKind::Resume,
            "clock" => RecordKind::Clock,
            "random" => RecordKind::Random,
            "lock" => RecordKind::Lock,
            "chan" => RecordKind::Channel,
            "timer" => RecordKind::Timer,
            "alloc" => RecordKind::Alloc,
            _ => return None,
        })
    }
}

/// One recorded event.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceRecord {
    /// Global sequence number, starting at 1.
    pub seq: u64,
    /// The capability the operation required, if any.
    pub cap: Option<String>,
    /// Which worker observed it (always 0 in deterministic mode).
    pub worker: u32,
    pub kind: RecordKind,
    /// Hash of the payload, so the trace stays small and replay compares hashes.
    pub payload_hash: String,
    /// The payload itself, for the kinds replay must *reproduce* rather than
    /// merely compare — a bind call's decoded arguments, results and
    /// out-buffers (DEVIATIONS D-105). `None` for every other kind: a hash is
    /// enough when the event is rebuilt from the program, and a payload is
    /// needed only when the event happened in the host process.
    pub payload: Option<String>,
    /// The return value of the operation (0 for non-valued events).
    pub ret: i64,
    /// Out-buffers written by the call, hashed in order.
    pub out_bufs: Vec<String>,
    /// A synthetic handle id for resources the trace abstracts.
    pub synthetic_handle_id: u64,
}

impl TraceRecord {
    pub fn new(seq: u64, kind: RecordKind, payload_hash: impl Into<String>) -> TraceRecord {
        TraceRecord {
            seq,
            cap: None,
            worker: 0,
            kind,
            payload_hash: payload_hash.into(),
            payload: None,
            ret: 0,
            out_bufs: Vec::new(),
            synthetic_handle_id: 0,
        }
    }

    /// Attach the reproducible payload (see [`TraceRecord::payload`]); the
    /// payload hash is recomputed from it so the two never disagree.
    pub fn with_payload(mut self, payload: impl Into<String>) -> TraceRecord {
        let payload = payload.into();
        self.payload_hash = lattice_ast::hash::hash_str(&payload).to_string();
        self.payload = Some(payload);
        self
    }

    pub fn with_cap(mut self, cap: impl Into<String>) -> TraceRecord {
        self.cap = Some(cap.into());
        self
    }
    pub fn with_ret(mut self, ret: i64) -> TraceRecord {
        self.ret = ret;
        self
    }
    pub fn with_worker(mut self, worker: u32) -> TraceRecord {
        self.worker = worker;
        self
    }

    /// The wire form: tab-separated, one line per record. The ninth field is
    /// the payload (v4); v3 lines carry eight fields and decode with
    /// `payload: None`.
    pub fn encode(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            self.seq,
            self.cap.as_deref().unwrap_or("-"),
            self.worker,
            self.kind.tag(),
            self.payload_hash,
            self.ret,
            if self.out_bufs.is_empty() {
                "-".to_string()
            } else {
                self.out_bufs.join(",")
            },
            self.synthetic_handle_id,
            self.payload.as_deref().unwrap_or("-")
        )
    }

    /// Parse one line. Rejects rather than repairs: a malformed record is an
    /// error, never a defaulted one.
    pub fn decode(line: &str) -> Option<TraceRecord> {
        let line = line.trim_end_matches(['\n', '\r']);
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 8 && f.len() != 9 {
            return None;
        }
        Some(TraceRecord {
            seq: f[0].parse().ok()?,
            cap: if f[1] == "-" {
                None
            } else {
                Some(f[1].to_string())
            },
            worker: f[2].parse().ok()?,
            kind: RecordKind::from_tag(f[3])?,
            payload_hash: f[4].to_string(),
            payload: match f.get(8) {
                Some(&"-") | None => None,
                Some(p) => Some((*p).to_string()),
            },
            ret: f[5].parse().ok()?,
            out_bufs: if f[6] == "-" {
                Vec::new()
            } else {
                f[6].split(',').map(|s| s.to_string()).collect()
            },
            synthetic_handle_id: f[7].parse().ok()?,
        })
    }

    /// Two records agree when every semantic field agrees. The sequence number is
    /// part of agreement: it *is* the total order.
    pub fn agrees_with(&self, other: &TraceRecord) -> bool {
        self == other
    }
}

/// The file header.
pub fn header(seed: u64, count: u64) -> String {
    format!(
        "{}\t{}\t{}\t{}\n",
        std::str::from_utf8(LATR_MAGIC).expect("ascii magic"),
        LATR_VERSION,
        seed,
        count
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_round_trip() {
        let mut r = TraceRecord::new(7, RecordKind::Bind, "abcd")
            .with_cap("sql")
            .with_ret(-1);
        r.out_bufs = vec!["h1".into(), "h2".into()];
        r.synthetic_handle_id = 42;
        let line = r.encode();
        assert_eq!(TraceRecord::decode(&line), Some(r));
    }

    #[test]
    fn empty_fields_round_trip() {
        let r = TraceRecord::new(1, RecordKind::Schedule, "00");
        let line = r.encode();
        assert_eq!(TraceRecord::decode(&line), Some(r));
    }

    #[test]
    fn malformed_lines_are_rejected_not_defaulted() {
        assert!(TraceRecord::decode("1\t2\t3").is_none());
        assert!(TraceRecord::decode("x\t-\t0\tbind\tab\t0\t-\t0").is_none());
        assert!(TraceRecord::decode("1\t-\t0\tnonsense\tab\t0\t-\t0").is_none());
    }

    #[test]
    fn every_kind_has_a_stable_tag() {
        for k in [
            RecordKind::Bind,
            RecordKind::CapCheck,
            RecordKind::Schedule,
            RecordKind::Resume,
            RecordKind::Clock,
            RecordKind::Random,
            RecordKind::Lock,
            RecordKind::Channel,
            RecordKind::Timer,
            RecordKind::Alloc,
        ] {
            assert_eq!(RecordKind::from_tag(k.tag()), Some(k));
        }
    }

    #[test]
    fn headers_carry_the_version_and_seed() {
        let h = header(9, 3);
        assert!(h.starts_with("LATR\t4\t9\t3"));
    }
}
