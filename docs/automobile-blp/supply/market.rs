// Shared finite-mixture market calculations. Reduction order matches the benchmark.
use std::{env, fs, path::Path};
type V = Vec<f64>;
fn dot(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}
fn plus(x: &[f64], y: &[f64], k: f64) -> V {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).map(|(a, b)| a + k * b).collect()
}
struct Market {
    p: V,
    c: V,
    s: V,
    foreign: Vec<bool>,
    owner: Vec<usize>,
    nf: usize,
    w: V,
    a: V,
    u: V,
}
struct State {
    q: V,
    q0: V,
    s: V,
    gain: f64,
}
impl Market {
    // Stable direct calculation independent of stored probabilities.
    fn fresh(&self, h: &[f64]) -> State {
        let n = self.p.len();
        assert_eq!(h.len(), n);
        let mut q = vec![];
        let mut q0 = vec![];
        let mut s = vec![0.; n];
        let mut gain = 0.;
        for (i, row) in self.u.chunks_exact(n).enumerate() {
            let a = self.a[i];
            let w = self.w[i];
            let x = plus(row, h, -a);
            let b = x.iter().copied().fold(0., f64::max);
            let base = row.iter().copied().fold(0., f64::max);
            let den = (-b).exp() + x.iter().map(|y| (y - b).exp()).sum::<f64>();
            let old = (-base).exp() + row.iter().map(|y| (y - base).exp()).sum::<f64>();
            gain += w * ((b - base) + (den.ln() - old.ln())) / a;
            q0.push((-b).exp() / den);
            for j in 0..n {
                let t = (x[j] - b).exp() / den;
                s[j] += w * t;
                q.push(t);
            }
        }
        State { q, q0, s, gain }
    }
    fn firm_average(&self, row: &[f64], m: &[f64], u: &mut [f64]) {
        u.fill(0.);
        for j in 0..m.len() {
            u[self.owner[j]] += row[j] * m[j];
        }
    }
    fn margins(&self, x: &[f64], h: &[f64]) -> V {
        plus(&plus(&self.p, &self.c, -1.), &plus(x, h, -1.), 1.)
    }
    fn foc(&self, b: &State, m: &[f64]) -> V {
        let n = m.len();
        let mut u = vec![0.; self.nf];
        let mut g = vec![0.; n];
        for (i, row) in b.q.chunks_exact(n).enumerate() {
            self.firm_average(row, m, &mut u);
            for j in 0..n {
                g[j] += self.w[i] * row[j] * (1. - self.a[i] * (m[j] - u[self.owner[j]]));
            }
        }
        g
    }
    fn residual(&self, f: &[f64]) -> f64 {
        f.iter()
            .zip(&self.s)
            .map(|(g, s)| {
                let r = g.abs() / s;
                assert!(r.is_finite());
                r
            })
            .fold(0., f64::max)
    }
}
fn seller_profit(m: &Market, s: &State, margins: &[f64], f: usize) -> f64 {
    (0..m.p.len())
        .filter(|&k| m.owner[k] == f)
        .map(|k| s.s[k] * margins[k])
        .sum()
}
fn direct(m: &Market, x: &[f64], h: &[f64], js: &[usize], amount: f64) -> f64 {
    let mut y = x.to_vec();
    for &j in js {
        y[j] -= amount;
    }
    seller_profit(m, &m.fresh(&y), &m.margins(&y, h), m.owner[js[0]])
}
// Baseline finite-mixture diagnostic; no claim of equilibrium or statistical coverage.
fn supply_array(path: &Path, n: usize) -> V {
    let bytes = fs::read(path).unwrap();
    assert_eq!(
        bytes.len(),
        n * 8,
        "wrong raw f64 array length: {}",
        path.display()
    );
    let v: V = bytes
        .chunks_exact(8)
        .map(|b| f64::from_le_bytes(b.try_into().unwrap()))
        .collect();
    assert!(
        v.iter().all(|x| x.is_finite()),
        "nonfinite input: {}",
        path.display()
    );
    v
}
fn supply_load(csv: &Path, inputs: &Path) -> Vec<Market> {
    let t = supply_array(&inputs.join("theta.bin"), 16);
    let d = supply_array(&inputs.join("delta.bin"), 2217);
    let c = supply_array(&inputs.join("costs.bin"), 2217);
    let mut ms: Vec<_> = (0..20)
        .map(|_| Market {
            p: vec![],
            c: vec![],
            s: vec![],
            foreign: vec![],
            owner: vec![],
            nf: 0,
            w: vec![],
            a: vec![],
            u: vec![],
        })
        .collect();
    let mut design = vec![vec![]; 20];
    for (j, l) in fs::read_to_string(csv.join("blp_products.csv"))
        .unwrap()
        .lines()
        .skip(1)
        .enumerate()
    {
        let r: Vec<_> = l.split(',').collect();
        let f = |k: usize| r[k].parse::<f64>().unwrap();
        let y = f(0) as usize - 1971;
        let m = &mut ms[y];
        m.p.push(f(6));
        m.c.push(c[j]);
        m.s.push(f(5));
        m.owner.push(f(3) as usize);
        m.foreign.push(r[4] != "US");
        m.nf = m.nf.max(1 + f(3) as usize);
        design[y].push((d[j], [1., f(7), f(8), f(9), f(11)]));
    }
    for l in fs::read_to_string(csv.join("blp_agents.csv"))
        .unwrap()
        .lines()
        .skip(1)
    {
        let r: V = l.split(',').map(|x| x.parse().unwrap()).collect();
        let y = r[0] as usize - 1971;
        let m = &mut ms[y];
        let a = t[15] / r[7];
        assert!(a > 0. && r[1] > 0.);
        m.w.push(r[1]);
        m.a.push(a);
        let mut z = [0.; 5];
        let mut pos = 0;
        for k in 0..5 {
            for h in 0..=k {
                z[k] += t[pos] * r[2 + h];
                pos += 1
            }
        }
        for (j, (delta, x)) in design[y].iter().enumerate() {
            m.u.push(delta + dot(x, &z) - a * m.p[j]);
        }
    }
    assert_eq!(ms.iter().map(|m| m.p.len()).sum::<usize>(), 2217);
    let draws = ms[0].w.len();
    assert!(
        matches!(draws, 200 | 4096),
        "expected 200 or 4096 draws per market"
    );
    for m in &ms {
        assert_eq!(m.w.len(), draws, "inconsistent market draw counts");
        assert!(m.p.iter().all(|p| *p > 0.));
    }
    ms
}
