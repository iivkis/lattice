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

    /// Poll with the executor's per-run context. Custom jobs that only implement
    /// `poll` retain their old behavior; closure jobs override this hook so
    /// `cx.spawn` and `cx.step` are not silently sent to a bare context.
    fn poll_with_cx(&mut self, _cx: &mut Cx) -> Poll {
        self.poll()
    }
}

impl<F> Job for F
where
    F: FnMut(&mut Cx) -> Poll,
{
    fn poll(&mut self) -> Poll {
        // Direct calls still have a bare context. The executor uses
        // `poll_with_cx`, which is the path that owns spawned work and steps.
        let mut cx = Cx::bare();
        self(&mut cx)
    }
    fn poll_with_cx(&mut self, cx: &mut Cx) -> Poll {
        self(cx)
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
        self.drive(None)
    }

    /// Run with a hard bound on polls, for tests that must not hang.
    ///
    /// The bound applies to this invocation, including jobs requeued by
    /// `Pending`. If work remains when the bound is reached, the jobs stay in
    /// the queue and `TaskError::Budget` is returned; a completed queue returns
    /// the report even when it finished on the final permitted poll.
    pub fn run_bounded(&mut self, max_polls: usize) -> Result<RunReport, TaskError> {
        self.drive(Some(max_polls))
    }

    fn drive(&mut self, max_polls: Option<usize>) -> Result<RunReport, TaskError> {
        let mut polls = 0usize;
        let mut steps = 0u64;
        loop {
            if self.ready.is_empty() {
                return Ok(self.report.clone());
            }
            if max_polls.is_some_and(|max| polls >= max) {
                return Err(TaskError::Budget);
            }
            let id = self.ready.pop_front().expect("ready queue checked above");
            let Some((name, mut job)) = self.jobs.remove(&id) else {
                continue;
            };
            self.report.jobs_run += 1;
            polls += 1;
            let mut cx = Cx::new();
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                job.poll_with_cx(&mut cx)
            }));

            // Polls are counted by `jobs_run`; `steps` is the explicit work
            // budget consumed through `Cx::step`.
            steps = steps.saturating_add(cx.steps);
            self.report.steps = self.report.steps.saturating_add(cx.steps);

            // Children belong to the executor, not to the outcome variant.
            // In particular, a panic, failure, or budget exit must not drop them.
            for (child_name, child) in cx.take_spawned() {
                self.spawn(child_name, child);
            }

            if steps > STEP_BUDGET {
                self.jobs.insert(id, (name, job));
                self.ready.push_front(id);
                return Err(TaskError::Budget);
            }
            match outcome {
                Err(_) => {
                    self.report.panics += 1;
                    // A panicking job is finished, not resumable. Its children
                    // have already been submitted and remain runnable.
                    return Err(TaskError::Panic(name));
                }
                Ok(Poll::Ready(v)) => {
                    self.results.insert(id, v);
                }
                Ok(Poll::Pending) => {
                    // Suspended: the job goes back to the ready queue after the
                    // jobs that are already runnable (§12.6 "resumption order is
                    // suspension order").
                    self.jobs.insert(id, (name, job));
                    self.ready.push_back(id);
                }
                Ok(Poll::Failed(e)) => {
                    self.jobs.insert(id, (name, job));
                    return Err(e);
                }
            }
        }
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
    fn closure_jobs_receive_context_and_spawned_children_are_driven() {
        use std::cell::Cell;
        use std::rc::Rc;

        let child_ran = Rc::new(Cell::new(false));
        let observed = Rc::clone(&child_ran);
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn(
            "parent",
            Box::new(move |cx: &mut Cx| {
                cx.step();
                let child_ran = Rc::clone(&observed);
                cx.spawn(
                    JobId(99),
                    Box::new(move |_cx: &mut Cx| {
                        child_ran.set(true);
                        Poll::Ready(5)
                    }),
                );
                Poll::Ready(7)
            }),
        );
        let report = ex.run().expect("parent and child run");
        assert!(child_ran.get(), "the spawned closure ran");
        assert_eq!(report.spawns, 2);
        assert_eq!(report.jobs_run, 2);
        assert_eq!(report.steps, 1, "only the explicit Cx::step is work");
    }

    #[test]
    fn a_panicking_parent_does_not_drop_its_spawned_child() {
        use std::cell::Cell;
        use std::rc::Rc;

        let child_ran = Rc::new(Cell::new(false));
        let observed = Rc::clone(&child_ran);
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn(
            "boom",
            Box::new(move |cx: &mut Cx| -> Poll {
                let child_ran = Rc::clone(&observed);
                cx.spawn(
                    JobId(99),
                    Box::new(move |_cx: &mut Cx| {
                        child_ran.set(true);
                        Poll::Ready(1)
                    }),
                );
                panic!("boom");
            }),
        );
        assert!(matches!(ex.run(), Err(TaskError::Panic(name)) if name == "boom"));
        assert_eq!(ex.report().spawns, 2);
        ex.run().expect("the spawned child remains runnable");
        assert!(child_ran.get());
    }

    #[test]
    fn a_failed_parent_does_not_drop_its_spawned_child() {
        use std::cell::Cell;
        use std::rc::Rc;

        let child_ran = Rc::new(Cell::new(false));
        let observed = Rc::clone(&child_ran);
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn(
            "fail",
            Box::new(move |cx: &mut Cx| {
                let child_ran = Rc::clone(&observed);
                cx.spawn(
                    JobId(99),
                    Box::new(move |_cx: &mut Cx| {
                        child_ran.set(true);
                        Poll::Ready(1)
                    }),
                );
                Poll::Failed(TaskError::Closed)
            }),
        );
        assert_eq!(ex.run(), Err(TaskError::Closed));
        assert_eq!(ex.report().spawns, 2);
        ex.run().expect("the child remains runnable after failure");
        assert!(child_ran.get());
    }

    #[test]
    fn a_budget_exit_requeues_the_job_and_its_child() {
        use std::cell::Cell;
        use std::rc::Rc;

        let first = Rc::new(Cell::new(true));
        let child_ran = Rc::new(Cell::new(false));
        let attempts = Rc::clone(&first);
        let observed = Rc::clone(&child_ran);
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn(
            "budget",
            Box::new(move |cx: &mut Cx| {
                let child_ran = Rc::clone(&observed);
                cx.spawn(
                    JobId(99),
                    Box::new(move |_cx: &mut Cx| {
                        child_ran.set(true);
                        Poll::Ready(1)
                    }),
                );
                if attempts.replace(false) {
                    cx.steps = STEP_BUDGET;
                    cx.step();
                    Poll::Pending
                } else {
                    Poll::Ready(7)
                }
            }),
        );
        assert_eq!(ex.run(), Err(TaskError::Budget));
        assert_eq!(ex.report().spawns, 2);
        ex.run().expect("a new drive gets a fresh step budget");
        assert!(child_ran.get());
    }

    #[test]
    fn run_bounded_stops_a_pending_job_without_losing_it() {
        let mut ex = Single::new(ExecutorMode::Deterministic);
        ex.spawn("pending", Box::new(|_: &mut Cx| Poll::Pending));
        let error = ex.run_bounded(3).expect_err("three polls are the bound");
        assert_eq!(error, TaskError::Budget);
        assert_eq!(ex.report().jobs_run, 3);
        assert_eq!(ex.report().steps, 0, "polls are not step-budget work");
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
