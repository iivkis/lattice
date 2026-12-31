//! Task identities and the executor modes (§12.6).

use lattice_ast::diag::{Diagnostic, ErrorCode};

/// The mode an executor runs in. Only `Deterministic` supports the replay
/// theorem (§12.6): single thread, virtual clock, seeded PRNG, recorded
/// scheduling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecutorMode {
    Single,
    Deterministic,
    Multi,
}

impl ExecutorMode {
    pub fn workers(self) -> usize {
        match self {
            ExecutorMode::Single | ExecutorMode::Deterministic => 1,
            ExecutorMode::Multi => super::default_workers(),
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            ExecutorMode::Single => "single",
            ExecutorMode::Deterministic => "deterministic",
            ExecutorMode::Multi => "multi",
        }
    }
    #[cfg(test)]
    fn is_replayable(self) -> bool {
        matches!(self, ExecutorMode::Deterministic)
    }
}

/// A task handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JobId(pub u64);

/// Failures the executor itself can report. None of them may be turned into a
/// silent success: the runtime is allowed to lose progress, never to lie.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TaskError {
    /// The step budget was exhausted (a liveness bound, not a semantic one).
    Budget,
    /// The task panicked; the executor records it instead of aborting the process.
    Panic(String),
    /// A join on a task that never completed.
    Abandoned(JobId),
    /// A channel closed while a task was waiting on it.
    Closed,
}

impl TaskError {
    pub fn diagnostic(&self) -> Diagnostic {
        let msg = match self {
            TaskError::Budget => "execution exceeded the step budget".to_string(),
            TaskError::Panic(m) => format!("task panicked: {m}"),
            TaskError::Abandoned(id) => format!("task {} was abandoned", id.0),
            TaskError::Closed => "channel closed while a task was waiting".to_string(),
        };
        Diagnostic::new(ErrorCode::Concurrency, lattice_ast::Span::dummy(), msg)
            .with_subcode("EXEC")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_deterministic_mode_claims_replay() {
        assert!(ExecutorMode::Deterministic.is_replayable());
        assert!(!ExecutorMode::Single.is_replayable());
        assert!(!ExecutorMode::Multi.is_replayable());
        assert_eq!(ExecutorMode::Deterministic.workers(), 1);
        assert_eq!(
            ExecutorMode::Multi.workers(),
            super::super::default_workers()
        );
    }

    #[test]
    fn executor_errors_are_structured() {
        let d = TaskError::Budget.diagnostic();
        assert_eq!(d.code, ErrorCode::Concurrency);
        assert_eq!(d.subcode, Some("EXEC"));
    }
}
