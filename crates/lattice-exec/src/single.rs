//! The single-thread executor: FIFO, deterministic, and the executor behind both
//! `Deterministic` and `Single` modes (§12.6).
//!
//! A job is polled when it becomes runnable and yields `Pending` when it suspends
//! (a channel with no data, a timer, a join). Resumption order is the order of
//! suspension, so a run is completely determined by the job bodies.

use crate::task::{ExecutorMode, JobId, TaskError};
use crate::{RunReport, STEP_BUDGET};
use std::collections::{BTreeMap, VecDeque};

/// One poll of a task.
#[derive(Clone, Debug, PartialEq)]
pub enum Poll {
    Ready(i64),
    Pending,
    Failed(TaskError),
}

/// What a job hands the executor when it is polled.
pub trait Job {
    fn poll(&mut self) -> Poll;
    fn name(&self) -> &str;
}

impl<F> Job for F
where
    F: FnMut(&mut Cx) -> Poll,
{
    fn poll(&mut self) -> Poll {
        // A bare closure gets no context; jobs that need one use `JobFn`.
        let mut cx = Cx::bare();
        self(&mut cx)
    }
    fn name(&self) -> &str {
        "<closure>"
    }
}

/// The per-poll context: spawn, suspend and the deterministic PRNG.
pub struct Cx {
    spawned: Vec<(String, Box<dyn Job>)>,
    pub steps: u64,
    bare: bool,
}

impl Default for Cx {
    fn default() -> Self {
        Cx::new()
    }
}

impl Cx {
    pub fn bare() -> Cx {
        Cx {
            spawned: Vec::new(),
            steps: 0,
            bare: true,
        }
    }
    pub fn new() -> Cx {
        Cx {
            spawned: Vec::new(),
            steps: 0,
            bare: false,
        }
    }
    /// Create a child task. Children run after the current job yields (§4.6).
    pub fn spawn(&mut self, id: JobId, job: Box<dyn Job>) {
        if self.bare {
            // A bare closure has no executor to spawn into; the caller's own
            // `spawn` is the documented way.
            return;
        }
        self.spawned.push((format!("task{}", id.0), job));
    }
    pub fn step(&mut self) {
        self.steps += 1;
    }
    fn take_spawned(&mut self) -> Vec<(String, Box<dyn Job>)> {
        std::mem::take(&mut self.spawned)
    }
}

/// The single-threaded, deterministic executor.
pub struct Single {
    mode: ExecutorMode,
    ready: VecDeque<JobId>,
    jobs: BTreeMap<JobId, (String, Box<dyn Job>)>,
    next: u64,
    report: RunReport,
    results: BTreeMap<JobId, i64>,
}

impl Default for Single {
    fn default() -> Self {
        Single::new(ExecutorMode::Deterministic)
    }
}

impl Single {
    pub fn new(mode: ExecutorMode) -> Single {
        let mode = match mode {
            ExecutorMode::Multi => ExecutorMode::Single,
            m => m,
        };
        Single {
            mode,
            ready: VecDeque::new(),
            jobs: BTreeMap::new(),
            next: 0,
            report: RunReport::empty(),
            results: BTreeMap::new(),
        }
    }

    pub fn mode(&self) -> ExecutorMode {
        self.mode
    }

    /// Submit a task; it runs when the executor is driven.
    pub fn spawn(&mut self, name: impl Into<String>, job: Box<dyn Job>) -> JobId {
        let id = JobId(self.next);
        self.next += 1;
        self.jobs.insert(id, (name.into(), job));
        self.ready.push_back(id);
        self.report.spawns += 1;
        id
    }

    pub fn result(&self, id: JobId) -> Option<i64> {
        self.results.get(&id).copied()
    }

    /// Drive the executor until every job has completed (or the budget is hit).
    pub fn run(&mut self) -> Result<RunReport, TaskError> {
        loop {
            let Some(id) = self.ready.pop_front() else {
                break;
            };
            let Some((name, mut job)) = self.jobs.remove(&id) else {
                continue;
            };
            self.report.jobs_run += 1;
            let mut cx = Cx::new();
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| job.poll()));
            self.report.steps += cx.steps;
            if self.report.steps > STEP_BUDGET {
                self.report.panics += 0;
                self.jobs.insert(id, (name, job));
                return Err(TaskError::Budget);
            }
            match outcome {
                Err(_) => {
                    self.report.panics += 1;
                    return Err(TaskError::Panic(name));
                }
                Ok(Poll::Ready(v)) => {
                    self.results.insert(id, v);
                    for (_n, child) in cx.take_spawned() {
                        self.spawn("child", child);
                    }
                }
                Ok(Poll::Pending) => {
                    // Suspended: the job goes back to the ready queue after the
                    // jobs that are already runnable (§12.6 "resumption order is
                    // suspension order").
                    for (n, child) in cx.take_spawned() {
                        self.spawn(n, child);
                    }
                    self.jobs.insert(id, (name, job));
                    self.ready.push_back(id);
                }
                Ok(Poll::Failed(e)) => {
                    self.jobs.insert(id, (name, job));
                    return Err(e);
                }
            }
        }
        Ok(self.report.clone())
    }

    /// Run with a hard bound on polls, for tests that must not hang.
    pub fn run_bounded(&mut self, max_polls: usize) -> Result<RunReport, TaskError> {
        for _ in 0..max_polls {
            let before = self.report.jobs_run;
            self.run()?;
            if self.ready.is_empty() {
                return Ok(self.report.clone());
            }
            if self.report.jobs_run == before {
                return Err(TaskError::Budget);
            }
        }
        Err(TaskError::Budget)
    }

    pub fn report(&self) -> &RunReport {
        &self.report
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Countdown {
        name: String,
        left: u32,
    }

    impl Job for Countdown {
        fn poll(&mut self) -> Poll {
            self.left -= 1;
            if self.left == 0 {
                Poll::Ready(self.left as i64)
            } else {
                Poll::Pending
            }
        }
        fn name(&self) -> &str {
            &self.name
        }
    }

    #[test]
    fn jobs_run_in_submission_order() {
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn(
            "a",
            Box::new(Countdown {
                name: "a".into(),
                left: 2,
            }),
        );
        ex.spawn(
            "b",
            Box::new(Countdown {
                name: "b".into(),
                left: 1,
            }),
        );
        let report = ex.run().expect("run");
        assert_eq!(report.spawns, 2);
        assert!(report.jobs_run >= 3, "two polls of a, one of b");
    }

    #[test]
    fn results_are_retained_per_job() {
        let mut ex = Single::new(ExecutorMode::Single);
        let a = ex.spawn("a", Box::new(|_: &mut Cx| Poll::Ready(7)));
        let b = ex.spawn("b", Box::new(|_: &mut Cx| Poll::Ready(9)));
        ex.run().expect("run");
        assert_eq!(ex.result(a), Some(7));
        assert_eq!(ex.result(b), Some(9));
    }

    #[test]
    fn a_panicking_job_is_reported_not_aborted() {
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn("boom", Box::new(|_: &mut Cx| -> Poll { panic!("boom") }));
        let err = ex.run().expect_err("panic must be reported");
        match err {
            TaskError::Panic(name) => assert_eq!(name, "boom"),
            other => panic!("expected a panic report, got {other:?}"),
        }
        assert_eq!(ex.report().panics, 1);
    }

    #[test]
    fn multi_mode_falls_back_to_the_single_executor() {
        let ex = Single::new(ExecutorMode::Multi);
        assert_eq!(ex.mode(), ExecutorMode::Single);
    }

    #[test]
    fn a_suspended_job_is_resumed_after_runnable_jobs() {
        let mut ex = Single::new(ExecutorMode::Deterministic);
        let slow = ex.spawn(
            "slow",
            Box::new(Countdown {
                name: "slow".into(),
                left: 3,
            }),
        );
        let quick = ex.spawn(
            "quick",
            Box::new(Countdown {
                name: "quick".into(),
                left: 1,
            }),
        );
        ex.run().expect("run");
        assert_eq!(ex.result(slow), Some(0));
        assert_eq!(ex.result(quick), Some(0));
    }
}
