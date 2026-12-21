//! One linear combination of utility, log cost and CEX moments.
//! Inference uses the full Jacobian in market::eval.
use super::{curvature, flat, linear, mm, Market, State, K};
impl State {
    pub fn survey(&self, m: &Market) -> [f64; 20] {
        let n = m.shares.len();
        let mut v = [0.; 20];
        // Class and income denominators are fixed on the inverted path.
        for (s, x) in m.shares.iter().zip(&m.x) {
            for r in 0..8 {
                v[10 + r] += s * x[9 + r % 4];
            }
        }
        for (a, p) in m.agents.iter().zip(self.p.chunks_exact(n)) {
            let mut inside = 0.;
            for (pattern, ids) in &m.vehicle_groups {
                let mass = a.w * ids.iter().map(|&j| p[j]).sum::<f64>();
                inside += mass;
                for r in 0..8 {
                    v[r] += mass * pattern[r % 4] * a.z[r / 4];
                }
            }
            for r in 8..10 {
                v[r] += inside * a.z[r - 6];
                v[10 + r] += a.w * a.z[r - 6];
            }
        }
        v
    }
    /// lambda is the cost adjoint. The second solve removes the mean utility
    /// adjustment implicit in matching every observed share.
    pub fn score(
        &self,
        m: &Market,
        d: &[f64],
        c: &[f64],
        survey: &[f64; 10],
    ) -> Result<[f64; K], String> {
        let n = m.shares.len();
        let na = m.agents.len();
        assert_eq!((d.len(), c.len()), (n, n));
        let mut lambda = vec![0.; n];
        for (f, mat) in m.firms.iter().zip(&self.matrices) {
            let mut b: Vec<_> = f.iter().map(|&j| [c[j] / self.costs[j]]).collect();
            linear(mat.clone(), &mut b, false)?;
            for (&j, v) in f.iter().zip(b) {
                lambda[j] = v[0];
            }
        }
        let eta = &self.markup;
        let mut g = [0.; K];
        let mut z = vec![0.; na * n];
        let mut rhs: Vec<_> = d.iter().map(|&x| [x]).collect();
        for (i, ((a, p), row)) in m
            .agents
            .iter()
            .zip(self.p.chunks_exact(n))
            .zip(z.chunks_exact_mut(n))
            .enumerate()
        {
            let alpha = self.slopes[i];
            let mut direct = 0.;
            for f in &m.firms {
                let (mut ep, mut lp, mut elp) = (0., 0., 0.);
                for &j in f {
                    ep += eta[j] * p[j];
                    lp += lambda[j] * p[j];
                    elp += lambda[j] * eta[j] * p[j];
                }
                direct += elp - ep * lp;
                for &j in f {
                    row[j] = alpha * (lambda[j] * (eta[j] - ep) - lp * eta[j]);
                }
            }
            for k in 6..9 {
                g[k] += a.w * direct * a.a[k];
            }
            for (pattern, ids) in &m.vehicle_groups {
                let mut reward = survey[8] * a.z[2] + survey[9] * a.z[3];
                for r in 0..4 {
                    reward += pattern[r] * (survey[r] * a.z[0] + survey[4 + r] * a.z[1]);
                }
                for &j in ids {
                    row[j] += reward;
                }
            }
            let avg = super::dot(row, p);
            for j in 0..n {
                row[j] = a.w * p[j] * (row[j] - avg);
                rhs[j][0] += row[j];
            }
        }
        linear(curvature(m, &self.p), &mut rhs, true)?;
        for ((a, p), row) in m
            .agents
            .iter()
            .zip(self.p.chunks_exact(n))
            .zip(z.chunks_exact_mut(n))
        {
            let avg = super::dot(flat(&rhs), p);
            for j in 0..n {
                row[j] -= a.w * p[j] * (rhs[j][0] - avg);
            }
        }
        let zx = mm(&z, flat(&m.x), na, K, n, false, false);
        for (a, row) in m.agents.iter().zip(zx.chunks_exact(K)) {
            for k in 0..K {
                g[k] += row[k] * a.a[k];
            }
        }
        Ok(g)
    }
}
