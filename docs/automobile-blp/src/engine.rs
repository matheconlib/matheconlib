use super::stats::{Design, Profile, Score};
use super::{data, fs, mv, offsets, prepare, solve, Cache, Counts, Market, Path};
use std::time::Instant;
extern "C" {
    fn dpotrs_(
        u: *const u8,
        n: *const i32,
        nrhs: *const i32,
        a: *const f64,
        lda: *const i32,
        b: *mut f64,
        ldb: *const i32,
        info: *mut i32,
    );
    fn cblas_dgemm(
        order: i32,
        ta: i32,
        tb: i32,
        m: i32,
        n: i32,
        k: i32,
        alpha: f64,
        a: *const f64,
        lda: i32,
        b: *const f64,
        ldb: i32,
        beta: f64,
        c: *mut f64,
        ldc: i32,
    );
}
fn gram_solve(rows: &[f64], diag: &[f64], rhs: &mut [f64], factor: &mut [f64]) {
    let n = diag.len();
    let r = rows.len() / n;
    assert_eq!(rows.len(), n * r);
    assert_eq!(factor.len(), n * n);
    assert_eq!(rhs.len(), n);
    let d = n as i32;
    let mut info = 0;
    unsafe {
        super::cblas_dsyrk(
            101,
            121,
            112,
            d,
            r as i32,
            -1.,
            rows.as_ptr(),
            d,
            0.,
            factor.as_mut_ptr(),
            d,
        );
        for j in 0..n {
            factor[j * n + j] += diag[j];
        }
        super::dposv_(
            b"L".as_ptr(),
            &d,
            &1,
            factor.as_mut_ptr(),
            &d,
            rhs.as_mut_ptr(),
            &d,
            &mut info,
        );
    }
    assert_eq!(info, 0, "pricing or demand factorization");
}
pub struct State {
    pub start: usize,
    pub m: Market,
    pub groups: Vec<Vec<usize>>,
    cache: Cache,
    factors: Vec<Vec<f64>>,
    pub c: Vec<f64>,
    q: Vec<f64>,
    margin: Vec<f64>,
    s: Vec<f64>,
    pub counts: Counts,
    pub loss: f64,
    z: Vec<f64>,
    x: Vec<f64>,
    p: Vec<f64>,
    w_sqrt: Vec<f64>,
    own: Vec<usize>,
}
impl State {
    fn new(start: usize, m: Market, ids: &[usize]) -> Self {
        let n = m.products.len();
        let r = m.agents.len();
        let mut by_id = std::collections::BTreeMap::new();
        for (j, &id) in ids.iter().enumerate() {
            by_id.entry(id).or_insert_with(Vec::new).push(j)
        }
        let groups = by_id.into_values().collect::<Vec<Vec<usize>>>();
        let factors = groups
            .iter()
            .map(|ix| vec![0.; ix.len() * ix.len()])
            .collect();
        let mut own = vec![0; n];
        for (f, ix) in groups.iter().enumerate() {
            for &j in ix {
                own[j] = f
            }
        }
        let cache = Cache::init(&m);
        let z = m.agents.iter().flat_map(|a| a.v).collect();
        let x = m.products.iter().flat_map(|a| a.x).collect();
        let p = m.products.iter().map(|a| a.p).collect();
        let w_sqrt = m.agents.iter().map(|a| a.w.sqrt()).collect();
        Self {
            start,
            m,
            groups,
            cache,
            factors,
            c: vec![0.; n],
            q: vec![0.; n * r],
            margin: vec![0.; n],
            s: vec![0.; n],
            counts: Counts::default(),
            loss: 0.,
            z,
            x,
            p,
            w_sqrt,
            own,
        }
    }
    pub fn delta(&self) -> &[f64] {
        &self.cache.d
    }
    fn primal(&mut self, t: &[f64; 16], carry: bool) {
        let timer = Instant::now();
        let cache = &mut self.cache;
        let n = self.p.len();
        let r = self.m.agents.len();
        let v = offsets(&self.m, t);
        let tab = prepare(&v, &cache.d);
        if !carry {
            cache.b = super::eye(n)
        }
        let (d, value) = solve(
            &tab,
            std::mem::take(&mut cache.d),
            &cache.w,
            &cache.log_s,
            &mut cache.b,
            &mut self.counts,
            false,
        );
        cache.d = d;
        self.loss = value.loss;
        self.s = value.s;
        self.counts.solve += timer.elapsed().as_secs_f64();
        let timer = Instant::now();
        let mut diag = vec![0.; n];
        let mut scaled = tab.f;
        for (i, (row, qr)) in scaled
            .chunks_exact_mut(n)
            .zip(self.q.chunks_exact_mut(n))
            .enumerate()
        {
            let a = &self.m.agents[i];
            let b = a.w * t[15] / a.y;
            let w = b.sqrt();
            let inv = 1. / value.den[i];
            for j in 0..n {
                let q = row[j] * value.x[j] * inv;
                qr[j] = q;
                diag[j] += q * b;
                row[j] = q * w;
            }
        }
        let kmax = self.groups.iter().map(Vec::len).max().unwrap();
        let mut block = vec![0.; kmax * r];
        let mut dm = vec![0.; kmax];
        let mut rhs = vec![0.; kmax];
        for (ix, chol) in self.groups.iter().zip(&mut self.factors) {
            let k = ix.len();
            for (row, dst) in scaled.chunks_exact(n).zip(block.chunks_exact_mut(k)) {
                for (v, &j) in dst.iter_mut().zip(ix) {
                    *v = row[j];
                }
            }
            for (h, &j) in ix.iter().enumerate() {
                dm[h] = diag[j];
                rhs[h] = self.m.products[j].s
            }
            gram_solve(&block[..k * r], &dm[..k], &mut rhs[..k], chol);
            for (h, &j) in ix.iter().enumerate() {
                self.margin[j] = rhs[h];
                self.c[j] = self.p[j] - rhs[h];
            }
        }
        self.counts.prep += timer.elapsed().as_secs_f64();
    }
    fn reverse(&self, theta: &[f64; 16], s: &Score) -> [f64; 16] {
        let n = self.p.len();
        let r = self.m.agents.len();
        let mut lam = vec![0.; n];
        let mut buf = vec![0.; n];
        let mut diag = vec![0.; n];
        for (ix, chol) in self.groups.iter().zip(&self.factors) {
            let k = ix.len() as i32;
            let mut info = 0;
            for (h, &j) in ix.iter().enumerate() {
                buf[h] = s.b[self.start + j]
            }
            unsafe {
                dpotrs_(
                    b"L".as_ptr(),
                    &k,
                    &1,
                    chol.as_ptr(),
                    &k,
                    buf.as_mut_ptr(),
                    &k,
                    &mut info,
                );
            }
            assert_eq!(info, 0, "adjoint factor solve");
            for (h, &j) in ix.iter().enumerate() {
                lam[j] = buf[h];
                diag[j] = buf[h] * self.margin[j];
            }
        }
        // With observed shares fixed, dc = M^{-1} (dM) m. Differentiate
        // lambda' M m using two ownership-level contractions per draw.
        let mut source = s.r[self.start..self.start + n].to_vec();
        let mut dv = vec![0.; r * n];
        let mut scaled = vec![0.; r * n];
        let mut alpha = 0.;
        let mut mbar = vec![0.; self.groups.len()];
        let mut lbar = mbar.clone();
        for (i, ((row, h), sr)) in self
            .q
            .chunks_exact(n)
            .zip(dv.chunks_exact_mut(n))
            .zip(scaled.chunks_exact_mut(n))
            .enumerate()
        {
            let a = &self.m.agents[i];
            let wa = a.w * theta[15] / a.y;
            lbar.fill(0.);
            mbar.fill(0.);
            for j in 0..n {
                let f = self.own[j];
                lbar[f] += row[j] * lam[j];
                mbar[f] += row[j] * self.margin[j];
            }
            let mut avg = 0.;
            let mut d = 0.;
            for j in 0..n {
                let f = self.own[j];
                let val = diag[j] - self.margin[j] * lbar[f] - lam[j] * mbar[f];
                avg += row[j] * val;
                d += row[j] * diag[j];
                h[j] = val;
                sr[j] = self.w_sqrt[i] * row[j];
            }
            alpha += 0.5 * (avg + d) * a.w / a.y;
            for j in 0..n {
                h[j] = wa * row[j] * (h[j] - avg);
                source[j] += h[j];
            }
        }
        // Use the actual analytic share Jacobian, even after inverse Broyden.
        let mut fact = vec![0.; n * n];
        gram_solve(&scaled, &self.s, &mut source, &mut fact);
        let mut means = vec![0.; r];
        mv(&self.q, &source, &mut means, false, false);
        for (i, (row, h)) in self
            .q
            .chunks_exact(n)
            .zip(dv.chunks_exact_mut(n))
            .enumerate()
        {
            let a = &self.m.agents[i];
            let mut dp = 0.;
            for j in 0..n {
                h[j] += a.w * row[j] * (means[i] - source[j]);
                dp += self.p[j] * h[j];
            }
            alpha -= dp / a.y;
        }
        let mut temp = vec![0.; n * 5];
        let mut mat = [0.; 25];
        assert_eq!(self.z.len(), 5 * r);
        assert_eq!(self.x.len(), 5 * n);
        unsafe {
            cblas_dgemm(
                101,
                112,
                111,
                n as i32,
                5,
                r as i32,
                1.,
                dv.as_ptr(),
                n as i32,
                self.z.as_ptr(),
                5,
                0.,
                temp.as_mut_ptr(),
                5,
            );
            cblas_dgemm(
                101,
                112,
                111,
                5,
                5,
                n as i32,
                1.,
                self.x.as_ptr(),
                5,
                temp.as_ptr(),
                5,
                0.,
                mat.as_mut_ptr(),
                5,
            );
        }
        let mut result = [0.; 16];
        let mut k = 0;
        for j in 0..5 {
            for l in 0..=j {
                result[k] = mat[j * 5 + l];
                k += 1;
            }
        }
        result[15] = alpha;
        result
    }
}
pub struct Evaluation {
    pub theta: [f64; 16],
    pub delta: Vec<f64>,
    pub costs: Vec<f64>,
    pub grad: [f64; 16],
    pub score: Score,
    pub loss: f64,
}
pub struct Fit {
    pub states: Vec<State>,
    pub design: Design,
    pub workers: usize,
    pub carry: bool,
    pub times: [f64; 3],
}
fn parallel<S: Send, F: Fn(&mut S) + Sync>(x: &mut [S], workers: usize, f: F) {
    if workers == 1 {
        x.iter_mut().for_each(f);
        return;
    }
    // Hand out each mutable reference exactly once. Only task assignment locks.
    let work = std::sync::Mutex::new(x.iter_mut());
    let run = || loop {
        let state = work.lock().unwrap().next();
        match state {
            Some(v) => f(v),
            None => break,
        }
    };
    std::thread::scope(|s| {
        for _ in 1..workers {
            s.spawn(&run);
        }
        run();
    });
}
impl Fit {
    pub fn load(dir: &Path, workers: usize, carry: bool) -> Self {
        let ids: Vec<_> = fs::read_to_string(dir.join("blp_products.csv"))
            .unwrap()
            .lines()
            .skip(1)
            .map(|s| s.split(',').nth(3).unwrap().parse().unwrap())
            .collect();
        let design = Design::load(dir);
        let mut pos = 0;
        let mut states: Vec<_> = data(dir)
            .into_iter()
            .map(|m| {
                let n = m.products.len();
                let i = pos;
                pos += n;
                State::new(i, m, &ids[i..pos])
            })
            .collect();
        assert_eq!(pos, 2217);
        // Start long jobs first. Restore original observation order before reductions.
        states.sort_by_key(|s| std::cmp::Reverse(s.p.len()));
        Self {
            states,
            design,
            workers,
            carry,
            times: [0.; 3],
        }
    }
    pub fn eval(&mut self, t: [f64; 16], pr: &Profile) -> Evaluation {
        let now = Instant::now();
        let carry = self.carry;
        let workers = self.workers;
        parallel(&mut self.states, workers, |s| s.primal(&t, carry));
        let mut delta = vec![0.; 2217];
        let mut costs = vec![0.; 2217];
        let mut loss = 0_f64;
        for s in &self.states {
            let range = s.start..s.start + s.p.len();
            delta[range.clone()].copy_from_slice(s.delta());
            costs[range].copy_from_slice(&s.c);
            loss = loss.max(s.loss);
        }
        self.times[0] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        let score = pr.eval(&self.design, &delta, &costs);
        self.times[1] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        let mut gs: Vec<_> = self.states.iter().map(|s| (s, [0.; 16])).collect();
        parallel(&mut gs, workers, |z| z.1 = z.0.reverse(&t, &score));
        gs.sort_by_key(|g| g.0.start);
        let mut grad = [0.; 16];
        for (_, g) in gs {
            for j in 0..16 {
                grad[j] += g[j];
            }
        }
        assert!(grad.iter().all(|x| x.is_finite()));
        self.times[2] += now.elapsed().as_secs_f64();
        Evaluation {
            theta: t,
            delta,
            costs,
            score,
            grad,
            loss,
        }
    }
    pub fn forward(&self, e: &Evaluation) -> (Vec<f64>, Vec<f64>, f64) {
        let mut dd = vec![0.; 2217 * 16];
        let mut dc = dd.clone();
        let mut rows: Vec<_> = self.states.iter().map(|s| (s, (vec![], vec![]))).collect();
        parallel(&mut rows, self.workers, |z| {
            let s = z.0;
            let range = s.start..s.start + s.p.len();
            z.1 = super::forward::derivatives(
                &s.m,
                &s.groups,
                &e.theta,
                &e.delta[range.clone()],
                &e.costs[range],
            );
        });
        for (s, (d, c)) in rows {
            let sl = s.start * 16..(s.start + s.p.len()) * 16;
            dd[sl.clone()].copy_from_slice(&d);
            dc[sl].copy_from_slice(&c);
        }
        let mut err = 0_f64;
        for k in 0..16 {
            let g: f64 = (0..2217)
                .map(|i| e.score.r[i] * dd[i * 16 + k] + e.score.b[i] * dc[i * 16 + k])
                .sum();
            assert!(g.is_finite());
            err = err.max((g - e.grad[k]).abs());
        }
        (dd, dc, err)
    }
}
