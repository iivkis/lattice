//! Channels and ranked mutexes (§4.6, §12.3).
//!
//! A bounded channel is FIFO. A ranked mutex carries the static `LockLevel` rank
//! the type system proved; the runtime re-checks the order it observes and
//! reports a violation instead of deadlocking silently, because a deadlock would
//! be an unchecked wait.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use std::collections::VecDeque;
use std::sync::{Arc, Mutex, MutexGuard};

/// The multiset of ranks a thread currently holds, outermost first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeldRanks(pub Vec<u32>);

impl HeldRanks {
    /// Acquire `rank`: ranks must strictly decrease in acquisition order, so a
    /// held rank must always be greater than the one being taken (§4.6.3).
    #[allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15)
    pub fn acquire(&mut self, rank: u32) -> Result<(), Diagnostic> {
        if let Some(&top) = self.0.last() {
            if rank >= top {
                return Err(Diagnostic::new(
                    ErrorCode::LockOrder,
                    lattice_ast::Span::dummy(),
                    format!("lock-rank inversion: acquiring rank {rank} while holding rank {top}"),
                )
                .with_subcode("LOCK_RANK"));
            }
        }
        self.0.push(rank);
        Ok(())
    }
    pub fn release(&mut self, rank: u32) {
        if self.0.last() == Some(&rank) {
            self.0.pop();
        }
    }
    pub fn depth(&self) -> usize {
        self.0.len()
    }
}

/// A mutex with a static rank.
pub struct RankedMutex<T> {
    rank: u32,
    inner: Mutex<T>,
}

impl<T> RankedMutex<T> {
    pub fn new(rank: u32, value: T) -> RankedMutex<T> {
        RankedMutex {
            rank,
            inner: Mutex::new(value),
        }
    }
    pub fn rank(&self) -> u32 {
        self.rank
    }
    /// Lock, checking the rank against what the caller already holds.
    #[allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15)
    pub fn lock(&self, held: &mut HeldRanks) -> Result<RankedGuard<'_, T>, Diagnostic> {
        held.acquire(self.rank)?;
        match self.inner.lock() {
            Ok(g) => Ok(RankedGuard {
                guard: Some(g),
                rank: self.rank,
            }),
            Err(_) => {
                held.release(self.rank);
                Err(Diagnostic::new(
                    ErrorCode::Concurrency,
                    lattice_ast::Span::dummy(),
                    "mutex poisoned by a panicking holder",
                )
                .with_subcode("POISONED"))
            }
        }
    }
    pub fn get_mut(&mut self) -> &mut T {
        self.inner.get_mut().expect("exclusive access")
    }
}

/// A guard that remembers it must call `HeldRanks::release`.
pub struct RankedGuard<'a, T> {
    guard: Option<MutexGuard<'a, T>>,
    rank: u32,
}

impl<'a, T> RankedGuard<'a, T> {
    pub fn rank(&self) -> u32 {
        self.rank
    }
    pub fn value(&self) -> &T {
        self.guard.as_ref().expect("live guard")
    }
    pub fn value_mut(&mut self) -> &mut T {
        self.guard.as_mut().expect("live guard")
    }
    /// Release, clearing the rank entry.
    pub fn unlock(mut self, held: &mut HeldRanks) {
        self.guard = None;
        held.release(self.rank);
    }
}

/// A bounded FIFO channel.
pub fn bounded<T>(capacity: usize) -> (Sender<T>, Receiver<T>) {
    let shared = Arc::new(Mutex::new(ChannelState {
        queue: VecDeque::new(),
        capacity,
        closed: false,
    }));
    (
        Sender {
            shared: Arc::clone(&shared),
        },
        Receiver { shared },
    )
}

struct ChannelState<T> {
    queue: VecDeque<T>,
    capacity: usize,
    closed: bool,
}

pub struct Sender<T> {
    shared: Arc<Mutex<ChannelState<T>>>,
}

pub struct Receiver<T> {
    shared: Arc<Mutex<ChannelState<T>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SendError<T>(pub T);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrySendError<T> {
    Full(T),
    Closed(T),
}

impl<T> Sender<T> {
    /// Blocking send: blocks while the channel is full, fails when it is closed.
    pub fn send(&self, value: T) -> Result<(), SendError<T>> {
        let mut state = self.shared.lock().expect("channel lock");
        if state.closed {
            return Err(SendError(value));
        }
        if state.capacity > 0 && state.queue.len() >= state.capacity {
            // Deterministic back-pressure: the caller must poll the receiver. The
            // executor never blocks a thread inside the runtime, so a full channel
            // is a `Closed`-style failure here and a suspend in the VM.
            return Err(SendError(value));
        }
        state.queue.push_back(value);
        Ok(())
    }
    pub fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
        let mut state = self.shared.lock().expect("channel lock");
        if state.closed {
            return Err(TrySendError::Closed(value));
        }
        if state.capacity > 0 && state.queue.len() >= state.capacity {
            return Err(TrySendError::Full(value));
        }
        state.queue.push_back(value);
        Ok(())
    }
    pub fn close(&self) {
        let mut state = self.shared.lock().expect("channel lock");
        state.closed = true;
    }
    pub fn len(&self) -> usize {
        self.shared.lock().expect("channel lock").queue.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn is_closed(&self) -> bool {
        self.shared.lock().expect("channel lock").closed
    }
}

impl<T> Receiver<T> {
    /// Non-blocking receive: `None` when empty or closed.
    pub fn try_recv(&self) -> Option<T> {
        let mut state = self.shared.lock().expect("channel lock");
        state.queue.pop_front()
    }
    pub fn len(&self) -> usize {
        self.shared.lock().expect("channel lock").queue.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn is_closed(&self) -> bool {
        self.shared.lock().expect("channel lock").closed
    }
    /// Drain the channel in FIFO order.
    pub fn drain(&self) -> Vec<T> {
        let mut state = self.shared.lock().expect("channel lock");
        state.queue.drain(..).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channels_are_fifo_and_bounded() {
        let (tx, rx) = bounded(2);
        tx.send(1).unwrap();
        tx.send(2).unwrap();
        assert!(tx.send(3).is_err(), "capacity 2");
        assert_eq!(rx.try_recv(), Some(1));
        tx.send(3).unwrap();
        assert_eq!(rx.drain(), vec![2, 3]);
    }

    #[test]
    fn a_closed_channel_rejects_and_drains() {
        let (tx, rx) = bounded(4);
        tx.send(1).unwrap();
        tx.close();
        assert!(tx.send(2).is_err());
        assert_eq!(rx.try_recv(), Some(1));
        assert_eq!(rx.try_recv(), None);
        assert!(rx.is_closed());
    }

    #[test]
    fn lock_ranks_must_decrease() {
        let mut held = HeldRanks::default();
        held.acquire(3).unwrap();
        assert!(held.acquire(2).is_ok(), "lower rank is fine");
        let err = held.acquire(4).unwrap_err();
        assert_eq!(err.code, ErrorCode::LockOrder);
        assert_eq!(err.subcode, Some("LOCK_RANK"));
        assert_eq!(held.depth(), 2);
    }

    #[test]
    fn acquiring_the_same_rank_twice_is_an_inversion() {
        let mut held = HeldRanks::default();
        held.acquire(2).unwrap();
        assert!(held.acquire(2).is_err());
    }

    #[test]
    fn ranked_mutex_guards_release_the_rank() {
        let m = RankedMutex::new(5, 41u32);
        let mut held = HeldRanks::default();
        let g = m.lock(&mut held).expect("lock");
        assert_eq!(*g.value(), 41);
        g.unlock(&mut held);
        assert_eq!(held.depth(), 0);
        // A rank inversion is refused before the mutex is touched.
        held.acquire(1).unwrap();
        assert!(m.lock(&mut held).is_err());
    }
}
