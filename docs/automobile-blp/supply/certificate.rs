#[link(name = "Accelerate", kind = "framework")]
extern "C" {
    fn dgetrf_(
        m: *const i32,
        n: *const i32,
        a: *mut f64,
        lda: *const i32,
        ip: *mut i32,
        info: *mut i32,
    );
    fn dgetrs_(
        tr: *const u8,
        n: *const i32,
        nrhs: *const i32,
        a: *const f64,
        lda: *const i32,
        ip: *const i32,
        b: *mut f64,
        ldb: *const i32,
        info: *mut i32,
    );
}
fn scale(x: &[f64], k: f64) -> V {
    x.iter().map(|a| a * k).collect()
}
struct Lu {
    a: V,
    piv: Vec<i32>,
}
impl Lu {
    fn new(mut a: V, n: usize) -> Option<Self> {
        assert_eq!(a.len(), n * n);
        let mut piv = vec![0; n];
        let n = n as i32;
        let mut info = 0;
        unsafe {
            dgetrf_(&n, &n, a.as_mut_ptr(), &n, piv.as_mut_ptr(), &mut info);
        }
        (info == 0).then_some(Self { a, piv })
    }
    fn solve(&self, mut b: V) -> V {
        assert_eq!(b.len(), self.piv.len());
        let n = b.len() as i32;
        let mut info = 0;
        // LAPACK sees the transpose of the row-major state Jacobian.
        unsafe {
            dgetrs_(
                b"T".as_ptr(),
                &n,
                &1,
                self.a.as_ptr(),
                &n,
                self.piv.as_ptr(),
                b.as_mut_ptr(),
                &n,
                &mut info,
            )
        }
        assert_eq!(info, 0);
        b
    }
}
// Search for a positive revenue portfolio, with quantities held fixed on average.
// Only demand and prices are used after the initial candidate move is supplied.
struct Move {
    j: usize,
    d: f64,
    ds: V,
    dr: f64,
}
fn movement(m: &Market, q: &State, p: &[f64], js: &[usize], j: usize, d: f64) -> Move {
    let mut ds = vec![0.; js.len()];
    let mut sale = 0.;
    for (i, r) in q.q.chunks_exact(p.len()).enumerate() {
        let h = -m.a[i] * d;
        let rest = if r[j] < 0.95 {
            1. - r[j]
        } else {
            q.q0[i]
                + r.iter()
                    .enumerate()
                    .filter(|&(k, _)| k != j)
                    .map(|(_, v)| v)
                    .sum::<f64>()
        };
        let z = h.min(0.).exp();
        let y = (-h.max(0.)).exp();
        let den = rest * y + r[j] * z;
        // Draws with vanishing old probabilities can become relevant after a
        // large cut. Recompute their logit numerators relative to the new maximum.
        if den < 1e-100 || (r[j] == 0. && h > 100.) || (rest == 0. && h < -100.) {
            let util = |k: usize| {
                m.u[i * p.len() + k] - m.a[i] * (p[k] - m.p[k]) + if k == j { h } else { 0. }
            };
            let peak = (0..p.len()).map(util).fold(0., f64::max);
            let den2 = (-peak).exp() + (0..p.len()).map(|k| (util(k) - peak).exp()).sum::<f64>();
            let prob = |k: usize| (util(k) - peak).exp() / den2;
            sale += m.w[i] * prob(j);
            for (k, &t) in js.iter().enumerate() {
                ds[k] += m.w[i] * (prob(t) - r[t]);
            }
            continue;
        }
        let diff = if h > 0. { -(-h).exp_m1() } else { h.exp_m1() };
        let t = m.w[i] * (r[j] / den) * diff;
        sale += m.w[i] * r[j] * z / den;
        for (k, &h) in js.iter().enumerate() {
            ds[k] += t * if h == j { rest } else { -r[h] };
        }
    }
    let dr = d * sale + js.iter().zip(&ds).map(|(&j, &a)| p[j] * a).sum::<f64>();
    Move { j, d, dr, ds }
}
// For each product choose one of two signed perturbations. Solve D*mu=-delta_s,
// reselecting the moves according to the signs. Failures are not a nonexistence test.
fn portfolio(anchor: &Move, pairs: &[[Move; 2]]) -> Option<V> {
    let n = pairs.len();
    let mut side: Vec<usize> = anchor.ds.iter().map(|&v| usize::from(v > 0.)).collect();
    for _ in 0..32 {
        let mut matrix = vec![0.; n * n];
        for i in 0..n {
            for j in 0..n {
                matrix[i * n + j] = pairs[j][side[j]].ds[i] * if side[j] == 0 { 1. } else { -1. };
            }
        }
        let alpha = Lu::new(matrix, n)?.solve(scale(&anchor.ds, -1.));
        let mut stable = true;
        for i in 0..n {
            let new = usize::from(alpha[i] < 0.);
            if side[i] != new {
                stable = false;
                side[i] = new;
            }
        }
        if stable {
            let mut mass = vec![0.; 2 * n + 1];
            mass[0] = 1.;
            for i in 0..n {
                mass[1 + 2 * i + side[i]] = alpha[i].abs();
            }
            let sum = mass.iter().sum::<f64>();
            return Some(scale(&mass, 1. / sum));
        }
    }
    None
}
fn optimize(
    m: &Market,
    q: &State,
    p: &[f64],
    js: &[usize],
    anchor: &Move,
) -> Vec<(usize, f64, f64)> {
    let mut best = f64::NEG_INFINITY;
    let mut ans = vec![];
    for h in [
        0.1, 0.05, 0.03, 0.01, 0.003, 0.001, 0.0003, 0.0001, 0.00003, 0.00001, 0.000003, 0.000001,
        0.0000003, 0.0000001,
    ] {
        let pairs: Vec<_> = js
            .iter()
            .map(|&j| [-h, h].map(|a| movement(m, q, p, js, j, p[j] * a)))
            .collect();
        let Some(w) = portfolio(anchor, &pairs) else {
            continue;
        };
        let moves: Vec<_> = std::iter::once(anchor)
            .chain(pairs.iter().flatten())
            .collect();
        let gain = moves.iter().zip(&w).map(|(mv, v)| mv.dr * v).sum::<f64>();
        if gain > best {
            best = gain;
            ans = moves.iter().zip(w).map(|(mv, w)| (mv.j, mv.d, w)).collect();
        }
    }
    assert!(!ans.is_empty());
    ans
}

// are interpreted as exact binary64 values. Quantities and revenues concern js.
// Failure is conservative: (-infinity, infinity, infinity).
fn enclose(m: &Market, x: &[f64], js: &[usize], moves: &[(usize, f64, f64)]) -> (f64, f64, f64) {
    unsafe extern "C" {
        fn ito_enclose(
            n: usize,
            nd: usize,
            nf: usize,
            nm: usize,
            p: *const f64,
            x: *const f64,
            w: *const f64,
            a: *const f64,
            u: *const f64,
            js: *const usize,
            mj: *const usize,
            md: *const f64,
            mw: *const f64,
            out: *mut f64,
        );
    }
    let fail = (f64::NEG_INFINITY, f64::INFINITY, f64::INFINITY);
    let n = m.p.len();
    if n == 0
        || js.is_empty()
        || x.len() != n
        || m.a.len() != m.w.len()
        || n.checked_mul(m.w.len()) != Some(m.u.len())
    {
        return fail;
    }
    if [&m.p[..], x, &m.w[..], &m.a[..], &m.u[..]]
        .iter()
        .any(|v| v.iter().any(|z| !z.is_finite()))
        || m.w.iter().any(|z| *z < 0.)
        || m.a.iter().any(|z| *z < 0.)
    {
        return fail;
    }
    if js
        .iter()
        .enumerate()
        .any(|(k, j)| *j >= n || js[..k].contains(j))
    {
        return fail;
    }
    if moves
        .iter()
        .any(|(j, d, w)| !js.contains(j) || !d.is_finite() || !w.is_finite() || *w < 0.)
    {
        return fail;
    }
    let mj: Vec<usize> = moves.iter().map(|z| z.0).collect();
    let md: Vec<f64> = moves.iter().map(|z| z.1).collect();
    let mw: Vec<f64> = moves.iter().map(|z| z.2).collect();
    let mut out = [f64::NEG_INFINITY, f64::INFINITY, f64::INFINITY];
    unsafe {
        ito_enclose(
            n,
            m.w.len(),
            js.len(),
            moves.len(),
            m.p.as_ptr(),
            x.as_ptr(),
            m.w.as_ptr(),
            m.a.as_ptr(),
            m.u.as_ptr(),
            js.as_ptr(),
            mj.as_ptr(),
            md.as_ptr(),
            mw.as_ptr(),
            out.as_mut_ptr(),
        );
    }
    (out[0], out[1], out[2])
}
