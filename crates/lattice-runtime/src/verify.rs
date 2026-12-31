//! Replay verification: two traces must agree field for field (§12.6).

use crate::record::TraceRecord;
use crate::replay::{Replay, TraceError};
use lattice_ast::diag::Diagnostic;

/// Where two runs first disagree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Divergence {
    pub index: usize,
    pub recorded: TraceRecord,
    pub replayed: TraceRecord,
}

impl Divergence {
    pub fn diagnostic(&self) -> Diagnostic {
        Diagnostic::new(
            lattice_ast::ErrorCode::Bundle,
            lattice_ast::Span::dummy(),
            format!(
                "replay diverges at record {}: recorded {} (seq {}), replayed {} (seq {})",
                self.index,
                self.recorded.kind.tag(),
                self.recorded.seq,
                self.replayed.kind.tag(),
                self.replayed.seq
            ),
        )
        .with_subcode("REPLAY")
    }
}

/// The outcome of comparing a recorded trace with a replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayVerdict {
    Identical {
        records: usize,
    },
    Diverged(Box<Divergence>),
    /// Same records, different lengths: one run stopped early.
    LengthMismatch {
        recorded: usize,
        replayed: usize,
    },
    /// A readable v2 trace: verified, but no determinism claim.
    VerifiedWithoutClaim {
        records: usize,
    },
}

impl ReplayVerdict {
    pub fn is_deterministic(&self) -> bool {
        // A length mismatch is a failed comparison, not evidence of
        // determinism. Old traces are compared too, but retain their explicit
        // no-claim verdict even when every record agrees.
        matches!(self, ReplayVerdict::Identical { .. })
    }
    pub fn message(&self) -> String {
        match self {
            ReplayVerdict::Identical { records } => {
                format!("replay identical over {records} records")
            }
            ReplayVerdict::Diverged(d) => d.diagnostic().message,
            ReplayVerdict::LengthMismatch { recorded, replayed } => {
                format!("replay length differs: {recorded} recorded, {replayed} replayed")
            }
            ReplayVerdict::VerifiedWithoutClaim { records } => {
                format!("trace verifies over {records} records but predates the determinism claim")
            }
        }
    }
}

/// Compare a recorded trace with the trace of a re-run.
pub fn check_replay(recorded: &Replay, replayed: &Replay) -> Result<ReplayVerdict, TraceError> {
    // Version affects the claim we are allowed to make, not whether the
    // records are compared. In particular, an old trace with extra, missing,
    // or different events must not be accepted as a successful replay.
    let n = recorded.len().min(replayed.len());
    for i in 0..n {
        if !recorded.records[i].agrees_with(&replayed.records[i]) {
            return Ok(ReplayVerdict::Diverged(Box::new(Divergence {
                index: i,
                recorded: recorded.records[i].clone(),
                replayed: replayed.records[i].clone(),
            })));
        }
    }
    if recorded.len() != replayed.len() {
        return Ok(ReplayVerdict::LengthMismatch {
            recorded: recorded.len(),
            replayed: replayed.len(),
        });
    }
    if recorded.declared_version < crate::LATR_VERSION {
        return Ok(ReplayVerdict::VerifiedWithoutClaim {
            records: recorded.len(),
        });
    }
    Ok(ReplayVerdict::Identical {
        records: recorded.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::RecordKind;
    use crate::recorder::Recorder;

    fn run(seed: u64, n: u64) -> Replay {
        let r = Recorder::new(seed);
        for i in 0..n {
            r.event(RecordKind::Random, format!("{i:02x}"));
        }
        Replay::parse(&r.encode()).expect("parse")
    }

    #[test]
    fn the_same_inputs_replay_identically() {
        let a = run(7, 5);
        let b = run(7, 5);
        assert_eq!(
            check_replay(&a, &b),
            Ok(ReplayVerdict::Identical { records: 5 })
        );
        assert!(check_replay(&a, &b).unwrap().is_deterministic());
    }

    #[test]
    fn a_different_payload_diverges_at_the_right_index() {
        let a = run(7, 5);
        let mut b = run(7, 5);
        b.records[3].payload_hash = "ff".into();
        match check_replay(&a, &b) {
            Ok(ReplayVerdict::Diverged(d)) => assert_eq!(d.index, 3),
            other => panic!("expected divergence, got {other:?}"),
        }
    }

    #[test]
    fn a_short_replay_is_a_length_mismatch() {
        let a = run(7, 5);
        let b = run(7, 3);
        assert_eq!(
            check_replay(&a, &b),
            Ok(ReplayVerdict::LengthMismatch {
                recorded: 5,
                replayed: 3
            })
        );
    }

    #[test]
    fn a_v2_trace_verifies_without_a_claim() {
        let r = Recorder::new(1);
        r.event(RecordKind::Random, "00");
        let bytes = r.encode();
        let downgraded = String::from_utf8(bytes)
            .expect("utf8")
            .replacen("LATR\t4\t", "LATR\t2\t", 1)
            .into_bytes();
        let old = Replay::read_v2(&downgraded).expect("v2 reads");
        let fresh = run(1, 1);
        assert_eq!(
            check_replay(&old, &fresh),
            Ok(ReplayVerdict::VerifiedWithoutClaim { records: 1 })
        );

        let mut different = run(1, 1);
        different.records[0].payload_hash = "different".into();
        assert!(matches!(
            check_replay(&old, &different),
            Ok(ReplayVerdict::Diverged(_))
        ));
        let short = run(1, 0);
        let mismatch = check_replay(&old, &short).expect("compare old trace");
        assert!(matches!(mismatch, ReplayVerdict::LengthMismatch { .. }));
        assert!(!mismatch.is_deterministic());
    }
}
