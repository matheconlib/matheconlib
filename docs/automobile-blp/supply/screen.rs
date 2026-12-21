// For each draw, a subset of products belonging to one firm has a common
// absolute price cut P*x. Its complement includes the outside good.
struct Atom {
    w: f64,
    ell: f64,
    k: f64,
    beta: f64,
    q: f64,
}
struct Slice {
    draws: Vec<Atom>,
    scale: f64,
    profit: f64,
}
fn sigmoid(z: f64) -> f64 {
    let t = (-z.abs()).exp();
    if z >= 0. {
        1. / (1. + t)
    } else {
        t / (1. + t)
    }
}
// L(z)=log(1+exp z), H(z)=-Li_2(-exp z), H'=L. Landen reduction and reflection.
impl Slice {
    fn gain(&self, x: f64) -> f64 {
        self.draws
            .iter()
            .map(|d| {
                let q = sigmoid(d.ell + d.k * x);
                d.w * ((d.beta - self.scale * x) * q - d.beta * d.q)
            })
            .sum()
    }
    // Real arithmetic derivative enclosure. The f64 experiment has no outward rounding.
    fn range(&self, a: f64, b: f64) -> (f64, f64) {
        let (mut lo, mut hi) = (0., 0.);
        for d in &self.draws {
            let q = sigmoid(d.ell + d.k * a);
            let r = sigmoid(d.ell + d.k * b);
            let (v, u) = (q * (1. - q), r * (1. - r));
            let vmin = v.min(u);
            let vmax = if q <= 0.5 && r >= 0.5 { 0.25 } else { v.max(u) };
            let l = d.k * (d.beta - self.scale * b);
            let h = d.k * (d.beta - self.scale * a);
            lo += d.w * (-self.scale * r + l * if l >= 0. { vmin } else { vmax });
            hi += d.w * (-self.scale * q + h * if h >= 0. { vmax } else { vmin });
        }
        (lo, hi)
    }
}

#[derive(Default, Clone, Copy)]
struct Screen {
    best: f64,
    arg: f64,
    upper: f64,
    cells: usize,
    monotone: usize,
    depth: usize,
}
impl Screen {
    fn visit(
        &mut self,
        z: &Slice,
        l: f64,
        r: f64,
        gl: f64,
        gr: f64,
        depth: usize,
        tol: f64,
        mode: usize,
    ) {
        self.cells += 1;
        self.depth = self.depth.max(depth);
        for (x, g) in [(l, gl), (r, gr)] {
            if g > self.best {
                self.arg = x;
                self.best = g;
            }
        }
        let (lo, hi) = z.range(l, r);
        let h = r - l;
        let s = (gr - gl) / h;
        assert!(lo <= s + 1e-8 && s <= hi + 1e-8);
        let ub = if lo >= 0. || hi <= 0. {
            self.monotone += 1;
            gl.max(gr)
        } else if mode == 0 {
            // After subtracting the chord, energy is at most h*(hi-s)*(s-lo).
            gl.max(gr) + 0.5 * h * ((hi - s).max(0.) * (s - lo).max(0.)).sqrt()
        } else {
            // Intersect the two affine upper bounds from the same derivative bracket.
            gl.max(gr).max(gl + h * hi * (s - lo) / (hi - lo))
        };
        if ub <= self.best + tol {
            self.upper = self.upper.max(ub);
            return;
        }
        assert!(depth < 48, "depth limit, no conclusion");
        let mid = (l + r) / 2.;
        let gm = z.gain(mid);
        if gl >= gr {
            self.visit(z, l, mid, gl, gm, depth + 1, tol, mode);
            self.visit(z, mid, r, gm, gr, depth + 1, tol, mode);
        } else {
            self.visit(z, mid, r, gm, gr, depth + 1, tol, mode);
            self.visit(z, l, mid, gl, gm, depth + 1, tol, mode);
        }
    }
    fn solve(z: &Slice, tol: f64, mode: usize) -> Self {
        let mut s = Self::default();
        for (l, r) in [(0., 0.5), (-0.5, 0.)] {
            s.visit(z, l, r, z.gain(l), z.gain(r), 0, tol, mode);
        }
        assert!(s.upper + 1e-13 >= s.best && s.upper <= s.best + tol + 1e-13);
        s
    }
}
fn rich_slice(m: &Market, b: &State, margin: &[f64], j: usize) -> Slice {
    let n = m.p.len();
    let f = m.owner[j];
    let scale = m.p[j];
    let draws =
        m.u.chunks_exact(n)
            .enumerate()
            .map(|(i, row)| {
                let top = row
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .map(|(_, u)| *u)
                    .fold(0., f64::max);
                let den = (-top).exp()
                    + row
                        .iter()
                        .enumerate()
                        .filter(|(k, _)| *k != j)
                        .map(|(_, u)| (u - top).exp())
                        .sum::<f64>();
                let rest = top + den.ln();
                let ell = row[j] - rest;
                let other = (0..n)
                    .filter(|&k| k != j && m.owner[k] == f)
                    .map(|k| (row[k] - rest).exp() * margin[k])
                    .sum::<f64>();
                Atom {
                    w: m.w[i],
                    ell,
                    k: scale * m.a[i],
                    beta: margin[j] - other,
                    q: sigmoid(ell),
                }
            })
            .collect();
    Slice {
        draws,
        scale,
        profit: seller_profit(m, b, margin, f),
    }
}
fn sum_moves(m: &Market, b: &State, margin: &[f64]) -> V {
    let n = m.p.len();
    let mut g = vec![0.; 2 * n];
    for (i, row) in b.q.chunks_exact(n).enumerate() {
        for j in 0..n {
            let mut rest = b.q0[i];
            let mut other = 0.;
            for k in 0..n {
                if k != j {
                    rest += row[k];
                    if m.owner[k] == m.owner[j] {
                        other += row[k] * margin[k];
                    }
                }
            }
            let orig = other + row[j] * margin[j];
            for (k, rate) in [-0.01, 0.01].iter().enumerate() {
                let dp = m.p[j] * rate;
                let term = row[j] * (-m.a[i] * dp).exp();
                let new = (other + term * (margin[j] + dp)) / (rest + term);
                g[2 * j + k] += m.w[i] * (new - orig);
            }
        }
    }
    g
}
