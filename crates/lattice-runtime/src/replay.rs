//! Replaying a `.latr` trace (§12.6).
//!
//! v3 traces replay under the determinism theorem. v2 traces are *readable* — they
//! are not corrupt — but their records lack the global sequence, so no determinism
//! claim is made and the loader reports `E8003` / `LATR_TOO_OLD`.

use crate::record::{RecordKind, TraceRecord};
use crate::{LATR_MAGIC, LATR_VERSION};
use lattice_ast::diag::{Diagnostic, ErrorCode};

/// Anything that stops a trace from being replayed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceError {
    /// Not a `.latr` file at all.
    NotATrace,
    /// A version this build does not read.
    BadVersion(u32),
    /// A readable but older trace: verification succeeds, determinism is not
    /// claimed (`E8003`).
    TooOld(u32),
    /// A record could not be parsed.
    Malformed { line: usize },
    /// The header's record count disagrees with the body.
    CountMismatch { declared: u64, found: u64 },
    /// A sequence number is not dense from 1.
    SequenceGap { expected: u64, found: u64 },
}

impl TraceError {
    pub fn diagnostic(&self) -> Diagnostic {
        let (code, msg) = match self {
            TraceError::NotATrace => (ErrorCode::Bundle, "not a .latr trace".to_string()),
            TraceError::BadVersion(v) => (
                ErrorCode::Bundle,
                format!("unsupported .latr version {v}; this build writes {LATR_VERSION}"),
            ),
            TraceError::TooOld(v) => (
                ErrorCode::LatrTooOld,
                format!("trace version {v} is readable but carries no determinism claim"),
            ),
            TraceError::Malformed { line } => (
                ErrorCode::Bundle,
                format!("malformed trace record on line {line}"),
            ),
            TraceError::CountMismatch { declared, found } => (
                ErrorCode::Bundle,
                format!("trace declares {declared} records but contains {found}"),
            ),
            TraceError::SequenceGap { expected, found } => (
                ErrorCode::Bundle,
                format!("trace sequence gap: expected {expected}, found {found}"),
            ),
        };
        Diagnostic::new(code, lattice_ast::Span::dummy(), msg).with_subcode("LATR")
    }

    /// `E8003` is a *warning-level* outcome: the trace verifies, it just cannot
    /// support a determinism claim.
    pub fn is_fatal(&self) -> bool {
        !matches!(self, TraceError::TooOld(_))
    }
}

/// A parsed trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replay {
    pub version: u32,
    pub seed: u64,
    pub records: Vec<TraceRecord>,
    /// The version the file declared (before normalisation).
    pub declared_version: u32,
}

impl Replay {
    /// Parse and validate a trace. A v2 file yields `Err(TooOld)` after its
    /// framing, record count, and sequence have been checked. Use `read_v2` when
    /// the caller needs the records of an old trace for verification without a
    /// determinism claim.
    pub fn parse(bytes: &[u8]) -> Result<Replay, TraceError> {
        let replay = Self::parse_validated(bytes)?;
        if replay.version < LATR_VERSION {
            Err(TraceError::TooOld(replay.version))
        } else {
            Ok(replay)
        }
    }

    /// Parse the common wire format and enforce all structural invariants.
    /// Older versions are returned here so `read_v2` can verify their records,
    /// but they never bypass count or sequence validation.
    fn parse_validated(bytes: &[u8]) -> Result<Replay, TraceError> {
        let text = std::str::from_utf8(bytes).map_err(|_| TraceError::NotATrace)?;
        let mut lines = text.lines();
        let head = lines.next().ok_or(TraceError::NotATrace)?;
        let hf: Vec<&str> = head.split('\t').collect();
        if hf.len() != 4 || hf[0].as_bytes() != LATR_MAGIC {
            return Err(TraceError::NotATrace);
        }
        let version: u32 = hf[1].parse().map_err(|_| TraceError::NotATrace)?;
        let seed: u64 = hf[2].parse().map_err(|_| TraceError::NotATrace)?;
        let count: u64 = hf[3].parse().map_err(|_| TraceError::NotATrace)?;
        if version > LATR_VERSION {
            return Err(TraceError::BadVersion(version));
        }

        let mut records = Vec::new();
        for (i, line) in lines.enumerate() {
            if line.is_empty() {
                continue;
            }
            let rec = TraceRecord::decode(line).ok_or(TraceError::Malformed { line: i + 2 })?;
            records.push(rec);
        }
        if count != records.len() as u64 {
            return Err(TraceError::CountMismatch {
                declared: count,
                found: records.len() as u64,
            });
        }
        let replay = Replay {
            version,
            seed,
            records,
            declared_version: version,
        };
        replay.check_sequence()?;
        Ok(replay)
    }

    /// Read a trace for verification. Old traces remain readable, but only
    /// after the same count and dense-sequence checks as current traces. The
    /// caller must surface `E8003` and must not make a determinism claim.
    pub fn read_v2(bytes: &[u8]) -> Result<Replay, TraceError> {
        Self::parse_validated(bytes)
    }

    fn check_sequence(&self) -> Result<(), TraceError> {
        for (i, r) in self.records.iter().enumerate() {
            let expected = i as u64 + 1;
            if r.seq != expected {
                return Err(TraceError::SequenceGap {
                    expected,
                    found: r.seq,
                });
            }
        }
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    pub fn kinds(&self) -> Vec<RecordKind> {
        self.records.iter().map(|r| r.kind).collect()
    }
    pub fn by_kind(&self, kind: RecordKind) -> Vec<&TraceRecord> {
        self.records.iter().filter(|r| r.kind == kind).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recorder::Recorder;

    fn trace() -> Vec<u8> {
        let r = Recorder::new(11);
        r.event(RecordKind::Clock, "a");
        r.event(RecordKind::Bind, "b");
        r.encode()
    }

    #[test]
    fn a_v3_trace_parses_and_keeps_order() {
        let rep = Replay::parse(&trace()).expect("parse");
        assert_eq!(rep.version, 3);
        assert_eq!(rep.seed, 11);
        assert_eq!(rep.kinds(), vec![RecordKind::Clock, RecordKind::Bind]);
    }

    #[test]
    fn a_v2_trace_is_readable_but_not_trusted() {
        let mut bytes = trace();
        let text = String::from_utf8(bytes).expect("utf8");
        let downgraded = text.replacen("LATR\t3\t", "LATR\t2\t", 1);
        bytes = downgraded.into_bytes();
        match Replay::parse(&bytes) {
            Err(TraceError::TooOld(v)) => assert_eq!(v, 2),
            other => panic!("expected TooOld, got {other:?}"),
        }
        let rep = Replay::read_v2(&bytes).expect("v2 is readable");
        assert_eq!(rep.declared_version, 2);
        assert_eq!(rep.len(), 2);
        let d = TraceError::TooOld(2).diagnostic();
        assert_eq!(d.code, ErrorCode::LatrTooOld);
        assert_eq!(d.code.code(), "E8003");
        assert!(!TraceError::TooOld(2).is_fatal());
    }

    #[test]
    fn old_traces_also_validate_count_and_sequence() {
        let text = String::from_utf8(trace()).expect("utf8");
        let downgraded = text.replacen("LATR\t3\t", "LATR\t2\t", 1);
        let bad_count = downgraded.replacen("LATR\t2\t11\t2", "LATR\t2\t11\t3", 1);
        assert!(matches!(
            Replay::read_v2(bad_count.as_bytes()),
            Err(TraceError::CountMismatch { .. })
        ));

        let mut lines: Vec<String> = downgraded.lines().map(str::to_string).collect();
        lines[1] = lines[1].replacen("1\t", "7\t", 1);
        let bad_sequence = lines.join("\n") + "\n";
        assert!(matches!(
            Replay::read_v2(bad_sequence.as_bytes()),
            Err(TraceError::SequenceGap { .. })
        ));
    }

    #[test]
    fn a_future_version_is_refused() {
        let text = String::from_utf8(trace()).expect("utf8");
        let bumped = text.replacen("LATR\t3\t", "LATR\t99\t", 1);
        assert_eq!(
            Replay::parse(bumped.as_bytes()),
            Err(TraceError::BadVersion(99))
        );
    }

    #[test]
    fn junk_is_not_a_trace() {
        assert_eq!(Replay::parse(b"hello"), Err(TraceError::NotATrace));
        assert_eq!(Replay::parse(&[0xff, 0xfe]), Err(TraceError::NotATrace));
        assert_eq!(Replay::parse(b""), Err(TraceError::NotATrace));
    }

    #[test]
    fn a_count_mismatch_is_rejected() {
        let text = String::from_utf8(trace()).expect("utf8");
        let bad = text.replacen("LATR\t3\t11\t2", "LATR\t3\t11\t3", 1);
        assert!(matches!(
            Replay::parse(bad.as_bytes()),
            Err(TraceError::CountMismatch { .. })
        ));
    }

    #[test]
    fn a_sequence_gap_is_rejected() {
        let text = String::from_utf8(trace()).expect("utf8");
        let mut lines: Vec<&str> = text.lines().collect();
        let second = lines[2].replacen('2', "7", 1);
        lines[2] = &second;
        let bad = lines.join("\n") + "\n";
        assert!(matches!(
            Replay::parse(bad.as_bytes()),
            Err(TraceError::SequenceGap { .. })
        ));
    }
}
