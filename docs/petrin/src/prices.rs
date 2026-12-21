//! Post-estimation own and cross price effects with product qualities held fixed.
use super::{mm, Market, State};
impl State {
    pub fn price_matrix(&self, m: &Market) -> (Vec<f64>, f64) {
        let n = m.shares.len();
        let mut weighted = self.p.clone();
        let mut diag = vec![0.; n];
        for ((row, &alpha), a) in weighted
            .chunks_exact_mut(n)
            .zip(&self.slopes)
            .zip(&m.agents)
        {
            for j in 0..n {
                row[j] *= a.w * alpha;
                diag[j] += row[j];
            }
        }
        let mut d = mm(&self.p, &weighted, n, n, m.agents.len(), true, false);
        for j in 0..n {
            d[j * n + j] -= diag[j];
        }
        // Independently reweight probabilities after a simultaneous perturbation of all prices.
        // The outside option has zero perturbation and remains in the denominator.
        let u: Vec<_> = (0..n).map(|j| ((j + 1) as f64).sin()).collect();
        let shift = |h: f64| {
            let mut s = vec![0.; n];
            for ((p, &alpha), a) in self.p.chunks_exact(n).zip(&self.slopes).zip(&m.agents) {
                let mut denom = 1.;
                let mut x = vec![0.; n];
                for j in 0..n {
                    x[j] = p[j] * (-alpha * h * u[j]).exp();
                    denom += x[j] - p[j];
                }
                for j in 0..n {
                    s[j] += a.w * x[j] / denom;
                }
            }
            s
        };
        let h = 1e-5;
        let l = shift(-h);
        let r = shift(h);
        let mut err = 0.0_f64;
        for j in 0..n {
            err =
                err.max((super::dot(&d[j * n..(j + 1) * n], &u) - (r[j] - l[j]) / (2. * h)).abs());
        }
        (d, err)
    }
}
