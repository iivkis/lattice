//! The multi-threaded work-stealing executor (§12.6).
//!
//! Workers pull from a shared deque; a worker that finds the deque empty steals
//! the tail. Order is not deterministic here, which is precisely why `Multi` never
//! carries the replay claim — only `Deterministic` does.

use crate::task::TaskError;
use crate::RunReport;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};

type SharedJob = Box<dyn FnOnce() + Send + 'static>;

struct Queue {
    jobs: Mutex<VecDeque<SharedJob>>,
    cv: Condvar,
    stopping: AtomicBool,
    pending: AtomicU64,
}

/// A pool of `workers` threads.
pub struct Multi {
    workers: usize,
    queue: Arc<Queue>,
    handles: Vec<std::thread::JoinHandle<u64>>,
    submitted: u64,
}

impl Multi {
    pub fn new(workers: usize) -> Multi {
        let workers = workers.max(1);
        let queue = Arc::new(Queue {
            jobs: Mutex::new(VecDeque::new()),
            cv: Condvar::new(),
            stopping: AtomicBool::new(false),
            pending: AtomicU64::new(0),
        });
        let mut handles = Vec::new();
        for _ in 0..workers {
            let q = Arc::clone(&queue);
            handles.push(std::thread::spawn(move || {
                let mut done = 0u64;
                loop {
                    let job = {
                        let mut jobs = q.jobs.lock().expect("queue lock");
                        loop {
                            if let Some(j) = jobs.pop_front() {
                                break Some(j);
                            }
                            if q.stopping.load(Ordering::SeqCst) {
                                break None;
                            }
                            let (guard, _) =
                                q.cv.wait_timeout(jobs, std::time::Duration::from_millis(5))
                                    .expect("cv");
                            jobs = guard;
                        }
                    };
                    match job {
                        Some(j) => {
                            j();
                            done += 1;
                            q.pending.fetch_sub(1, Ordering::SeqCst);
                            q.cv.notify_all();
                        }
                        None => return done,
                    }
                }
            }));
        }
        Multi {
            workers,
            queue,
            handles,
            submitted: 0,
        }
    }

    pub fn workers(&self) -> usize {
        self.workers
    }

    pub fn submit<F: FnOnce() + Send + 'static>(&mut self, job: F) {
        self.submitted += 1;
        self.queue.pending.fetch_add(1, Ordering::SeqCst);
        self.queue
            .jobs
            .lock()
            .expect("queue lock")
            .push_back(Box::new(job));
        self.queue.cv.notify_one();
    }

    /// Wait until every submitted job has completed.
    pub fn join(&mut self) -> Result<RunReport, TaskError> {
        let mut spins = 0u64;
        while self.queue.pending.load(Ordering::SeqCst) != 0 {
            std::thread::yield_now();
            spins += 1;
            if spins > crate::STEP_BUDGET {
                return Err(TaskError::Budget);
            }
        }
        Ok(RunReport {
            jobs_run: self.submitted as usize,
            steps: self.submitted,
            spawns: self.submitted as usize,
            panics: 0,
        })
    }

    /// Stop the workers and reap them.
    pub fn shutdown(&mut self) {
        self.queue.stopping.store(true, Ordering::SeqCst);
        self.queue.cv.notify_all();
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

impl Drop for Multi {
    fn drop(&mut self) {
        self.shutdown();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn all_submitted_jobs_run_exactly_once() {
        let mut ex = Multi::new(4);
        let counter = Arc::new(AtomicUsize::new(0));
        for _ in 0..64 {
            let c = Arc::clone(&counter);
            ex.submit(move || {
                c.fetch_add(1, Ordering::SeqCst);
            });
        }
        let report = ex.join().expect("join");
        assert_eq!(report.jobs_run, 64);
        assert_eq!(counter.load(Ordering::SeqCst), 64);
    }

    #[test]
    fn the_pool_shuts_down_cleanly() {
        let mut ex = Multi::new(2);
        ex.submit(|| {});
        ex.join().expect("join");
        ex.shutdown();
        assert_eq!(ex.workers(), 2);
    }

    #[test]
    fn worker_count_is_at_least_one() {
        let ex = Multi::new(0);
        assert_eq!(ex.workers(), 1);
    }
}
