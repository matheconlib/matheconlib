//! Ordered execution for a parallel solve, one global reduction and a reverse pass.
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    mpsc, Arc,
};
use std::thread::{self, JoinHandle};
use std::{cell::Cell, marker::PhantomData};
type Job = Box<dyn FnOnce() + Send>;
type Batch<T> = Vec<(usize, Result<T, String>)>;
pub struct Workers {
    send: Vec<mpsc::Sender<Job>>,
    handles: Vec<JoinHandle<()>>,
    order: Arc<[usize]>,
    // A pool has one dispatcher; shared concurrent dispatch would interleave batches.
    _single_dispatcher: PhantomData<Cell<()>>,
}
impl Workers {
    /// Larger jobs first. Cost hints affect only scheduling.
    pub fn new(count: usize, costs: &[usize]) -> Self {
        assert!((1..=costs.len()).contains(&count));
        let mut order: Vec<_> = (0..costs.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(costs[i]));
        let mut pool = Self {
            send: vec![],
            handles: vec![],
            order: order.into(),
            _single_dispatcher: PhantomData,
        };
        if count > 1 {
            for _ in 0..count {
                let (tx, rx) = mpsc::channel::<Job>();
                pool.send.push(tx);
                pool.handles.push(thread::spawn(move || {
                    for job in rx {
                        job();
                    }
                }));
            }
        }
        pool
    }
    pub fn map<T: Send + 'static>(
        &self,
        f: impl Fn(usize) -> Result<T, String> + Send + Sync + 'static,
    ) -> Result<Vec<T>, String> {
        if self.send.is_empty() {
            return (0..self.order.len()).map(f).collect();
        }
        let (tx, rx) = mpsc::channel();
        let f = Arc::new(f);
        let next = Arc::new(AtomicUsize::new(0));
        for send in &self.send {
            let (f, next, order, reply) = (f.clone(), next.clone(), self.order.clone(), tx.clone());
            send.send(Box::new(move || {
                let mut out = Vec::new();
                while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    out.push((i, f(i)));
                }
                let _ = reply.send(out);
            }))
            .map_err(|_| "worker exited")?;
        }
        drop(tx);
        ordered(rx, self.send.len(), self.order.len())
    }
    /// Each thread keeps S. Its private channel either gets this batch's
    /// weights or closes to cancel reverse work if a solve or reduction fails.
    pub fn two_pass<S, T, W, U, R>(
        &self,
        solve: impl Fn(usize) -> Result<(T, S), String> + Send + Sync + 'static,
        combine: impl FnOnce(Vec<T>) -> Result<(R, W), String>,
        reverse: impl Fn(usize, S, &W) -> Result<U, String> + Send + Sync + 'static,
    ) -> Result<(R, Vec<U>), String>
    where
        S: 'static,
        T: Send + 'static,
        W: Send + Sync + 'static,
        U: Send + 'static,
    {
        let n = self.order.len();
        if self.send.is_empty() {
            let pairs = (0..n).map(solve).collect::<Result<Vec<_>, _>>()?;
            let (values, states): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
            let (result, weights) = combine(values)?;
            let scores = states
                .into_iter()
                .enumerate()
                .map(|(i, s)| reverse(i, s, &weights))
                .collect::<Result<_, _>>()?;
            return Ok((result, scores));
        }
        let (ready, partial) = mpsc::channel();
        let (done, scores) = mpsc::channel();
        let solve = Arc::new(solve);
        let reverse = Arc::new(reverse);
        let next = Arc::new(AtomicUsize::new(0));
        let mut resume = Vec::with_capacity(self.send.len());
        for send in &self.send {
            let (solve, reverse, next, order) = (
                solve.clone(),
                reverse.clone(),
                next.clone(),
                self.order.clone(),
            );
            let (ready, done) = (ready.clone(), done.clone());
            let (tx, rx) = mpsc::channel::<Arc<W>>();
            resume.push(tx);
            send.send(Box::new(move || {
                let mut values = Vec::new();
                let mut states = Vec::new();
                while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    values.push((
                        i,
                        solve(i).map(|(v, s)| {
                            states.push((i, s));
                            v
                        }),
                    ));
                }
                if ready.send(values).is_err() {
                    return;
                }
                drop(ready);
                if let Ok(weights) = rx.recv() {
                    let _ = done.send(
                        states
                            .into_iter()
                            .map(|(i, s)| (i, reverse(i, s, &weights)))
                            .collect(),
                    );
                }
            }))
            .map_err(|_| "worker exited")?;
        }
        drop(ready);
        drop(done);
        let (result, weights) = combine(ordered(partial, self.send.len(), n)?)?;
        let weights = Arc::new(weights);
        for tx in resume {
            tx.send(weights.clone())
                .map_err(|_| "worker lost its state")?;
        }
        Ok((result, ordered(scores, self.send.len(), n)?))
    }
}

fn ordered<T>(rx: mpsc::Receiver<Batch<T>>, workers: usize, n: usize) -> Result<Vec<T>, String> {
    let mut rows = Vec::with_capacity(n);
    for _ in 0..workers {
        rows.extend(rx.recv().map_err(|_| "incomplete worker batch")?);
    }
    rows.sort_unstable_by_key(|x| x.0);
    if rows.len() != n || rows.iter().enumerate().any(|(i, (k, _))| i != *k) {
        return Err("missing or repeated market".into());
    }
    rows.into_iter().map(|(_, v)| v).collect()
}

impl Drop for Workers {
    fn drop(&mut self) {
        self.send.clear();
        for handle in self.handles.drain(..) {
            if handle.join().is_err() && !thread::panicking() {
                panic!("worker panicked");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    const COSTS: [usize; 4] = [1, 8, 3, 5];

    fn assert_reusable(pool: &Workers) {
        assert_eq!(pool.map(|i| Ok(i * 2)).unwrap(), vec![0, 2, 4, 6]);
        let result = pool.two_pass(
            |i| Ok((i, i)),
            |values| Ok((values.iter().sum::<usize>(), 2)),
            |_, state, weight| Ok(state * weight),
        );
        assert_eq!(result.unwrap(), (6, vec![0, 2, 4, 6]));
    }

    #[test]
    fn map_returns_canonical_order_with_one_or_many_workers() {
        for count in [1, 3, 4] {
            let pool = Workers::new(count, &COSTS);
            assert_eq!(
                pool.map(|i| Ok(format!("market-{i}"))).unwrap().join(","),
                "market-0,market-1,market-2,market-3"
            );
            assert_reusable(&pool);
        }
    }

    #[test]
    fn repeated_batches_stay_on_the_original_team() {
        let pool = Workers::new(3, &COSTS);
        let team: Vec<_> = pool.handles.iter().map(|h| h.thread().id()).collect();
        assert_eq!(team.len(), 3);
        for _ in 0..4 {
            let ids = pool.map(|_| Ok(thread::current().id())).unwrap();
            assert!(ids.iter().all(|id| team.contains(id)));
            let ((), pairs) = pool
                .two_pass(
                    |_| Ok(((), thread::current().id())),
                    |_| Ok(((), ())),
                    |_, id, _| Ok((id, thread::current().id())),
                )
                .unwrap();
            assert!(pairs.iter().all(|(a, b)| team.contains(a) && a == b));
        }
    }

    #[test]
    fn two_pass_retains_non_send_state_on_its_original_thread() {
        for count in [1, 3, 4] {
            let pool = Workers::new(count, &COSTS);
            let result = pool.two_pass(
                |i| Ok((i, (thread::current().id(), Rc::new(Cell::new(i * 10))))),
                |values| {
                    assert_eq!(values, vec![0, 1, 2, 3]);
                    let weight = values.iter().sum::<usize>();
                    Ok((weight, weight))
                },
                |i, (owner, state), weight| {
                    assert_eq!(thread::current().id(), owner);
                    assert_eq!(state.get(), i * 10);
                    state.set(state.get() + weight);
                    Ok(state.get())
                },
            );
            assert_eq!(result.unwrap(), (6, vec![6, 16, 26, 36]));
        }
    }

    // Same two-market calculation as the OrderedMarketReduction Lean client.
    #[test]
    fn global_weight_applies_to_local_residuals() {
        for count in [1, 2] {
            let pool = Workers::new(count, &[1, 2]);
            let (weight, residuals) = pool
                .two_pass(
                    |i| Ok(([2., 3.][i], [4., 5.][i])),
                    |v| {
                        let weight = 1. / v.iter().sum::<f64>();
                        Ok((weight, weight))
                    },
                    |_, residual, weight| Ok(residual * weight),
                )
                .unwrap();
            assert_eq!(weight, 1. / 5.);
            assert_eq!(residuals, vec![4. / 5., 1.]);
        }
    }

    #[test]
    fn map_error_allows_reuse() {
        for count in [1, 3] {
            let pool = Workers::new(count, &COSTS);
            let result = pool.map(|i| {
                if i == 1 {
                    Err("map failed".into())
                } else {
                    Ok(i)
                }
            });
            assert_eq!(result.unwrap_err(), "map failed");
            assert_reusable(&pool);
        }
    }

    #[test]
    fn solve_error_cancels_reverse_and_allows_reuse() {
        for count in [1, 3] {
            let pool = Workers::new(count, &COSTS);
            let calls = Arc::new(AtomicUsize::new(0));
            let reverse_calls = calls.clone();
            let result = pool.two_pass(
                |i| {
                    if i == 1 {
                        Err("solve failed".into())
                    } else {
                        Ok((i, i))
                    }
                },
                |_| -> Result<((), ()), String> { panic!("combine after failed solve") },
                move |_, _, _| {
                    reverse_calls.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                },
            );
            assert_eq!(result.unwrap_err(), "solve failed");
            assert_reusable(&pool);
            assert_eq!(calls.load(Ordering::Relaxed), 0);
        }
    }

    #[test]
    fn combine_error_cancels_reverse_and_allows_reuse() {
        for count in [1, 3] {
            let pool = Workers::new(count, &COSTS);
            let calls = Arc::new(AtomicUsize::new(0));
            let reverse_calls = calls.clone();
            let result = pool.two_pass(
                |i| Ok((i, i)),
                |_| -> Result<((), ()), String> { Err("combine failed".into()) },
                move |_, _, _| {
                    reverse_calls.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                },
            );
            assert_eq!(result.unwrap_err(), "combine failed");
            assert_reusable(&pool);
            assert_eq!(calls.load(Ordering::Relaxed), 0);
        }
    }

    #[test]
    fn reverse_error_allows_reuse() {
        for count in [1, 3] {
            let pool = Workers::new(count, &COSTS);
            let result = pool.two_pass(
                |i| Ok((i, i)),
                |_| Ok(((), ())),
                |i, state, _| {
                    if i == 1 {
                        Err("reverse failed".into())
                    } else {
                        Ok(state)
                    }
                },
            );
            assert_eq!(result.unwrap_err(), "reverse failed");
            assert_reusable(&pool);
        }
    }

    fn gather(batches: Vec<Batch<usize>>, workers: usize, n: usize) -> Result<Vec<usize>, String> {
        let (tx, rx) = mpsc::channel();
        for batch in batches {
            tx.send(batch).unwrap();
        }
        drop(tx);
        ordered(rx, workers, n)
    }

    #[test]
    fn gather_checks_complete_unique_indices_and_batch_count() {
        assert_eq!(
            gather(vec![vec![(2, Ok(20)), (0, Ok(0))], vec![(1, Ok(10))]], 2, 3),
            Ok(vec![0, 10, 20])
        );
        for rows in [
            vec![(0, Ok(0))],
            vec![(0, Ok(0)), (0, Ok(1))],
            vec![(0, Ok(0)), (2, Ok(2))],
        ] {
            assert_eq!(
                gather(vec![rows], 1, 2).unwrap_err(),
                "missing or repeated market"
            );
        }
        assert_eq!(
            gather(vec![vec![]], 2, 0).unwrap_err(),
            "incomplete worker batch"
        );
        assert_eq!(
            gather(vec![vec![(0, Err("reply failed".into()))]], 1, 1).unwrap_err(),
            "reply failed"
        );
    }
}
