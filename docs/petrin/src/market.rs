// Finite-draw shares and utility inversion. Each row is rescaled once per trial.
use std::{collections::BTreeMap, fs, path::Path};
const TOL: f64 = 5e-14;
pub const K: usize = 13;
#[link(name = "Accelerate", kind = "framework")]
extern "C" {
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

    fn vvexp(out: *mut f64, x: *const f64, n: *const i32);
    fn cblas_dgemv(
        order: i32,
        trans: i32,
        m: i32,
        n: i32,
        a: f64,
        x: *const f64,
        lda: i32,
        b: *const f64,
        inc: i32,
        beta: f64,
        y: *mut f64,
        iy: i32,
    );
    fn cblas_dger(
        order: i32,
        m: i32,
        n: i32,
        alpha: f64,
        x: *const f64,
        ix: i32,
        y: *const f64,
        iy: i32,
        a: *mut f64,
        lda: i32,
    );
    fn cblas_dsyrk(
        order: i32,
        uplo: i32,
        trans: i32,
        n: i32,
        k: i32,
        alpha: f64,
        a: *const f64,
        lda: i32,
        beta: f64,
        c: *mut f64,
        ldc: i32,
    );
    fn dposv_(
        u: *const u8,
        n: *const i32,
        r: *const i32,
        a: *mut f64,
        lda: *const i32,
        b: *mut f64,
        ldb: *const i32,
        info: *mut i32,
    );
}
fn mm(a: &[f64], b: &[f64], m: usize, n: usize, k: usize, ta: bool, tb: bool) -> Vec<f64> {
    assert_eq!(a.len(), m * k);
    assert_eq!(b.len(), k * n);
    let mut c = vec![0.; m * n];
    unsafe {
        cblas_dgemm(
            101,
            if ta { 112 } else { 111 },
            if tb { 112 } else { 111 },
            m as i32,
            n as i32,
            k as i32,
            1.,
            a.as_ptr(),
            if ta { m as i32 } else { k as i32 },
            b.as_ptr(),
            if tb { k as i32 } else { n as i32 },
            0.,
            c.as_mut_ptr(),
            n as i32,
        );
    }
    c
}
fn flat<const N: usize>(a: &[[f64; N]]) -> &[f64] {
    a.as_flattened()
}
fn exp(x: &[f64]) -> Vec<f64> {
    let mut y = vec![0.; x.len()];
    unsafe {
        vvexp(y.as_mut_ptr(), x.as_ptr(), &(x.len() as i32));
    }
    y
}
fn mv(a: &[f64], x: &[f64], y: &mut [f64], trans: bool, add: bool) {
    let (m, n) = if trans {
        (x.len(), y.len())
    } else {
        (y.len(), x.len())
    };
    assert_eq!(a.len(), m * n);
    unsafe {
        cblas_dgemv(
            101,
            if trans { 112 } else { 111 },
            m as i32,
            n as i32,
            1.,
            a.as_ptr(),
            n as i32,
            x.as_ptr(),
            1,
            if add { 1. } else { 0. },
            y.as_mut_ptr(),
            1,
        )
    }
}
fn dot(x: &[f64], y: &[f64]) -> f64 {
    x.iter().zip(y).map(|(x, y)| x * y).sum()
}
struct Table {
    f: Vec<f64>,
    outside: Vec<f64>,
    center: Vec<f64>,
}
fn prepare(v: &[f64], center: &[f64]) -> Table {
    let mut tmp = v.to_vec();
    let mut b = Vec::with_capacity(v.len() / center.len());
    for row in tmp.chunks_exact_mut(center.len()) {
        let mut shift = 0_f64;
        for (z, c) in row.iter_mut().zip(center) {
            *z += c;
            shift = shift.max(*z)
        }
        b.push(-shift);
        for z in row {
            *z -= shift
        }
    }
    Table {
        f: exp(&tmp),
        outside: exp(&b),
        center: center.to_vec(),
    }
}
struct Value {
    s: Vec<f64>,
    g: Vec<f64>,
    loss: f64,
    den: Vec<f64>,
    x: Vec<f64>,
}
fn trial(table: &Table, d: &[f64], w: &[f64], log_target: &[f64]) -> Option<Value> {
    let mut x: Vec<_> = d.iter().zip(&table.center).map(|(d, c)| d - c).collect();
    if x.iter().any(|z| !z.is_finite() || z.abs() > 240.) {
        return None;
    }
    x = exp(&x);
    let mut den = table.outside.clone();
    mv(&table.f, &x, &mut den, false, true);
    let u: Vec<_> = w.iter().zip(&den).map(|(w, d)| w / d).collect();
    let mut s = vec![0.; d.len()];
    mv(&table.f, &u, &mut s, true, false);
    let mut g = Vec::with_capacity(d.len());
    let mut loss = 0_f64;
    for j in 0..s.len() {
        s[j] *= x[j];
        let r = log_target[j] - s[j].ln();
        if !r.is_finite() {
            return None;
        }
        loss = loss.max(r.abs());
        g.push(r)
    }
    Some(Value { s, g, loss, den, x })
}
fn eye(n: usize) -> Vec<f64> {
    let mut b = vec![0.; n * n];
    for i in 0..n {
        b[i * n + i] = 1.;
    }
    b
}
fn newton(table: &Table, w: &[f64], v: &Value) -> Option<Vec<f64>> {
    let n = v.s.len();
    let mut gram = vec![0.; n * n];
    let mut b = vec![0.; n * n];
    for j in 0..n {
        gram[j * n + j] = v.s[j];
        b[j * n + j] = v.s[j];
    }
    let mut weighted = table.f.clone();
    for (i, f) in weighted.chunks_exact_mut(n).enumerate() {
        let a = w[i].sqrt() / v.den[i];
        for j in 0..n {
            f[j] *= v.x[j] * a;
        }
    }
    // CBLAS row-major upper stores the Fortran lower triangle.
    unsafe {
        cblas_dsyrk(
            101,
            121,
            112,
            n as i32,
            w.len() as i32,
            -1.,
            weighted.as_ptr(),
            n as i32,
            1.,
            gram.as_mut_ptr(),
            n as i32,
        )
    }
    let mut info = 0;
    let size = n as i32;
    unsafe {
        dposv_(
            b"L".as_ptr(),
            &size,
            &size,
            gram.as_mut_ptr(),
            &size,
            b.as_mut_ptr(),
            &size,
            &mut info,
        );
    }
    if info != 0 {
        return None;
    }
    for j in 0..n {
        for k in 0..j {
            b.swap(j * n + k, k * n + j)
        }
    }
    Some(b)
}
#[derive(Clone, Copy, Default)]
struct Counts {
    steps: usize,
    evals: usize,
    fallback: usize,
    newtons: usize,
    loss: f64,
}
fn solve(
    table: &Table,
    mut d: Vec<f64>,
    w: &[f64],
    log_target: &[f64],
    b: &mut Vec<f64>,
    count: &mut Counts,
    adjust: bool,
) -> Result<(Vec<f64>, Value), String> {
    let n = d.len();
    let mut v = trial(table, &d, w, log_target).ok_or("invalid initial shares")?;
    count.evals += 1;
    let mut dir = vec![0.; n];
    let mut dx = vec![0.; n];
    let mut by = vec![0.; n];
    let mut bt = vec![0.; n];
    let mut cand = vec![0.; n];
    let mut diff = vec![0.; n];
    let out = w.iter().sum::<f64>() - log_target.iter().map(|s| s.exp()).sum::<f64>();
    for step in 0..=5000 {
        if v.loss <= TOL {
            count.loss = count.loss.max(v.loss);
            return Ok((d, v));
        }
        let mut next = None;
        let modes: &[i32] = if step > 0 && step % 25 == 0 {
            &[2, 1]
        } else {
            &[0, 1, 2]
        };
        'mode: for &mode in modes {
            if mode == 1 {
                count.fallback += 1;
                *b = eye(n)
            }
            if mode == 2 {
                count.newtons += 1;
                let Some(a) = newton(table, w, &v) else {
                    continue;
                };
                *b = a
            }
            mv(b, &v.g, &mut dir, false, false);
            if adjust && step == 0 && mode == 0 {
                let p0 = w
                    .iter()
                    .zip(&v.den)
                    .zip(&table.outside)
                    .map(|((wi, di), z)| wi * z / di)
                    .sum::<f64>();
                let shift = (p0 / out).ln();
                for z in &mut dir {
                    *z += shift;
                }
            }
            let mut factor = 1.;
            for _ in 0..if mode == 2 { 14 } else { 1 } {
                for j in 0..n {
                    dx[j] = dir[j] * factor;
                    cand[j] = d[j] + dx[j];
                }
                count.evals += 1;
                if let Some(trial) = trial(table, &cand, w, log_target) {
                    if trial.loss < v.loss {
                        next = Some(trial);
                        break 'mode;
                    }
                }
                factor *= 0.5;
            }
        }
        let u = match next {
            Some(u) => u,
            None if v.loss < 2e-13 => return Ok((d, v)),
            None => return Err(format!("No descent at {step}, residual {}", v.loss)),
        };
        count.steps += 1;
        for j in 0..n {
            diff[j] = v.g[j] - u.g[j]
        }
        mv(b, &diff, &mut by, false, false);
        let cross = dot(&dx, &by);
        if cross.abs() > 1e-10 * dot(&dx, &dx).sqrt() * dot(&by, &by).sqrt() {
            mv(b, &dx, &mut bt, true, false);
            for j in 0..n {
                by[j] = dx[j] - by[j]
            }
            unsafe {
                cblas_dger(
                    101,
                    n as i32,
                    n as i32,
                    1. / cross,
                    by.as_ptr(),
                    1,
                    bt.as_ptr(),
                    1,
                    b.as_mut_ptr(),
                    n as i32,
                )
            }
        } else {
            *b = eye(n)
        }
        std::mem::swap(&mut d, &mut cand);
        v = u;
    }
    Err("Convergence limit exceeded".into())
}

#[derive(Default)]
pub struct Market {
    pub year: u32,
    pub shares: Vec<f64>,
    pub prices: Vec<f64>,
    x: Vec<[f64; K]>,
    agents: Vec<Agent>,
    firms: Vec<Vec<usize>>,
    vehicle_groups: Vec<([f64; 4], Vec<usize>)>,
}
struct Agent {
    w: f64,
    a: [f64; K],
    z: [f64; 4],
}
pub struct Output {
    pub delta: Vec<f64>,
    pub costs: Vec<f64>,
    pub ddelta: Vec<[f64; K]>,
    pub dlogc: Vec<[f64; K]>,
    pub parts: [f64; 20],
    pub dparts: [[f64; K]; 20],
    pub parts2: [[f64; 20]; 20],
    pub error: f64,
    pub iterations: usize,
    /// Absolute residuals, computed only when cov=true.
    pub foc_error: f64,
    pub tangent_error: f64,
    pub min_price_slope: f64,
}
pub fn load(data: &Path) -> Vec<Market> {
    let mut markets = BTreeMap::<u32, Market>::new();
    let mut firms = BTreeMap::<(u32, u32), Vec<usize>>::new();
    for name in ["products", "agents"] {
        let text = fs::read_to_string(data.join(format!("petrin_{name}.csv"))).unwrap();
        for line in text.lines().skip(1).filter(|l| !l.is_empty()) {
            let row: Vec<_> = line.split(',').collect();
            let v = |j: usize| row[j].parse::<f64>().unwrap();
            let year = row[0].parse().unwrap();
            let m = markets.entry(year).or_default();
            m.year = year;
            if name == "products" {
                firms
                    .entry((year, row[2].parse().unwrap()))
                    .or_default()
                    .push(m.shares.len());
                m.shares.push(v(8));
                m.prices.push(v(9));
                m.x.push([
                    1.,
                    v(10),
                    v(12),
                    v(13),
                    v(14),
                    v(16),
                    -v(9),
                    -v(9),
                    -v(9),
                    v(17),
                    v(18),
                    v(19),
                    v(20),
                ]);
            } else {
                let f = v(13).ln() * v(8);
                m.agents.push(Agent {
                    w: v(1),
                    a: [
                        v(2),
                        v(3),
                        v(4),
                        v(5),
                        v(6),
                        v(7),
                        v(10) / v(9),
                        v(11) / v(9),
                        v(12) / v(9),
                        f,
                        f,
                        f,
                        f,
                    ],
                    z: [v(14), v(13), v(11), v(12)],
                });
            }
        }
    }
    for ((year, _), indices) in firms {
        markets.get_mut(&year).unwrap().firms.push(indices);
    }
    for m in markets.values_mut() {
        for (j, x) in m.x.iter().enumerate() {
            let pattern = [x[9], x[10], x[11], x[12]];
            if let Some((_, indices)) = m.vehicle_groups.iter_mut().find(|(p, _)| *p == pattern) {
                indices.push(j);
            } else {
                m.vehicle_groups.push((pattern, vec![j]));
            }
        }
        assert!(!m.shares.is_empty() && !m.agents.is_empty());
        assert!(m.shares.iter().all(|s| s.is_finite() && *s > 0.));
        assert!(m
            .agents
            .iter()
            .all(|a| a.w > 0. && a.w.is_finite() && a.a.iter().chain(&a.z).all(|x| x.is_finite())));
    }
    markets.into_values().collect()
}
#[link(name = "Accelerate", kind = "framework")]
extern "C" {
    fn dgesv_(
        n: *const i32,
        r: *const i32,
        a: *mut f64,
        lda: *const i32,
        ipiv: *mut i32,
        b: *mut f64,
        ldb: *const i32,
        info: *mut i32,
    );
}
// Symmetric matrix in full row-major storage; RHS transposed for LAPACK.
fn linear<const R: usize>(
    mut a: Vec<f64>,
    b: &mut [[f64; R]],
    positive: bool,
) -> Result<(), String> {
    let n = b.len();
    let ni = n as i32;
    let nr = R as i32;
    let mut packed = vec![0.; n * R];
    for j in 0..n {
        for k in 0..R {
            packed[k * n + j] = b[j][k];
        }
    }
    let mut info = 0;
    unsafe {
        if positive {
            dposv_(
                b"L".as_ptr(),
                &ni,
                &nr,
                a.as_mut_ptr(),
                &ni,
                packed.as_mut_ptr(),
                &ni,
                &mut info,
            );
        } else {
            let mut pivot = vec![0; n];
            dgesv_(
                &ni,
                &nr,
                a.as_mut_ptr(),
                &ni,
                pivot.as_mut_ptr(),
                packed.as_mut_ptr(),
                &ni,
                &mut info,
            );
        }
    }
    if info != 0 || packed.iter().any(|x| !x.is_finite()) {
        return Err(format!("linear solve failed: {info}"));
    }
    for j in 0..n {
        for k in 0..R {
            b[j][k] = packed[k * n + j];
        }
    }
    Ok(())
}
fn curvature(m: &Market, p: &[f64]) -> Vec<f64> {
    let n = m.shares.len();
    let mut weighted = p.to_vec();
    let mut h = vec![0.; n * n];
    for (a, row) in m.agents.iter().zip(weighted.chunks_mut(n)) {
        for j in 0..n {
            h[j * n + j] += a.w * row[j];
            row[j] *= a.w.sqrt();
        }
    }
    unsafe {
        cblas_dsyrk(
            101,
            121,
            112,
            n as i32,
            m.agents.len() as i32,
            -1.,
            weighted.as_ptr(),
            n as i32,
            1.,
            h.as_mut_ptr(),
            n as i32,
        );
    }
    for j in 0..n {
        for l in 0..j {
            h[j * n + l] = h[l * n + j];
        }
    }
    h
}

#[path = "adjoint.rs"]
pub mod adjoint;
pub struct State {
    pub delta: Vec<f64>,
    pub costs: Vec<f64>,
    p: Vec<f64>,
    slopes: Vec<f64>,
    matrices: Vec<Vec<f64>>,
    markup: Vec<f64>,
    min_price_slope: f64,
    error: f64,
    iterations: usize,
}
// The same inversion and pricing equations feed the adjoint and full Jacobian.
pub fn solve_market(m: &Market, theta: &[f64; K], warm: Option<&[f64]>) -> Result<State, String> {
    if theta.iter().any(|x| !x.is_finite()) {
        return Err("nonfinite theta".into());
    }
    let n = m.shares.len();
    let w: Vec<_> = m.agents.iter().map(|a| a.w).collect();
    let log_s: Vec<_> = m.shares.iter().map(|s| s.ln()).collect();
    let outside = w.iter().sum::<f64>() - m.shares.iter().sum::<f64>();
    if outside <= 0. {
        return Err("nonpositive outside share".into());
    }
    let center = match warm {
        Some(d) if d.len() == n && d.iter().all(|x| x.is_finite()) => d.to_vec(),
        Some(_) => return Err("invalid warm delta".into()),
        None => m.shares.iter().map(|s| (s / outside).ln()).collect(),
    };
    let na = m.agents.len();
    let ax: Vec<[f64; K]> = m
        .agents
        .iter()
        .map(|a| std::array::from_fn(|k| a.a[k] * theta[k]))
        .collect();
    let offsets = mm(flat(&ax), flat(&m.x), na, n, K, false, true);
    let table = prepare(&offsets, &center);
    let mut counts = Counts::default();
    let (delta, value) = solve(&table, center, &w, &log_s, &mut eye(n), &mut counts, true)?;
    let mut p = table.f;
    for (i, row) in p.chunks_mut(n).enumerate() {
        for j in 0..n {
            row[j] *= value.x[j] / value.den[i];
        }
    }
    let slopes: Vec<f64> = m
        .agents
        .iter()
        .map(|a| (6..9).map(|k| theta[k] * a.a[k]).sum())
        .collect();
    let min_price_slope = slopes.iter().copied().fold(f64::INFINITY, f64::min);
    let mut matrices = Vec::with_capacity(m.firms.len());
    for f in &m.firms {
        let nf = f.len();
        let mut mat = vec![0.; nf * nf];
        if min_price_slope >= 0. {
            let mut packed = vec![0.; nf * m.agents.len()];
            for (i, (a, row)) in m.agents.iter().zip(p.chunks(n)).enumerate() {
                let wa = a.w * slopes[i];
                let root = wa.sqrt();
                for (jj, &j) in f.iter().enumerate() {
                    mat[jj * nf + jj] += wa * row[j];
                    packed[i * nf + jj] = root * row[j];
                }
            }
            unsafe {
                cblas_dsyrk(
                    101,
                    121,
                    112,
                    nf as i32,
                    m.agents.len() as i32,
                    -1.,
                    packed.as_ptr(),
                    nf as i32,
                    1.,
                    mat.as_mut_ptr(),
                    nf as i32,
                );
            }
            for j in 0..nf {
                for l in 0..j {
                    mat[j * nf + l] = mat[l * nf + j];
                }
            }
        } else {
            // Negative slopes are allowed as trial points; use a signed accumulation.
            for (i, (a, row)) in m.agents.iter().zip(p.chunks(n)).enumerate() {
                for (jj, &j) in f.iter().enumerate() {
                    let q = a.w * slopes[i] * row[j];
                    mat[jj * nf + jj] += q;
                    for (ll, &l) in f.iter().enumerate() {
                        mat[jj * nf + ll] -= q * row[l];
                    }
                }
            }
        }
        matrices.push(mat);
    }
    let mut markup = vec![0.; n];
    for (f, mat) in m.firms.iter().zip(&matrices) {
        let mut b: Vec<_> = f.iter().map(|&j| [m.shares[j]]).collect();
        linear(mat.clone(), &mut b, false)?;
        for (&j, v) in f.iter().zip(b) {
            markup[j] = v[0];
        }
    }
    let costs: Vec<_> = m.prices.iter().zip(&markup).map(|(p, z)| p - z).collect();
    if costs.iter().any(|c| !c.is_finite() || *c <= 0.) {
        return Err(format!("nonpositive or nonfinite costs in {}", m.year));
    }

    Ok(State {
        delta,
        costs,
        p,
        slopes,
        matrices,
        markup,
        min_price_slope,
        error: value.loss,
        iterations: counts.steps,
    })
}
pub fn eval(
    m: &Market,
    theta: &[f64; K],
    warm: Option<&[f64]>,
    cov: bool,
) -> Result<Output, String> {
    let n = m.shares.len();
    let na = m.agents.len();
    let State {
        delta,
        costs,
        p,
        slopes,
        matrices,
        markup,
        min_price_slope,
        error,
        iterations,
    } = solve_market(m, theta, warm)?;
    let avgx = mm(&p, flat(&m.x), na, K, n, false, false);
    let wa: Vec<[f64; K]> = m
        .agents
        .iter()
        .map(|a| std::array::from_fn(|k| a.w * a.a[k]))
        .collect();
    let weighted = mm(&p, flat(&wa), n, K, na, true, false);
    let mut wax = wa.clone();
    for (a, x) in wax.iter_mut().zip(avgx.chunks_exact(K)) {
        for k in 0..K {
            a[k] *= x[k];
        }
    }
    let second = mm(&p, flat(&wax), n, K, na, true, false);
    let mut ddelta: Vec<[f64; K]> =
        m.x.iter()
            .enumerate()
            .map(|(j, x)| std::array::from_fn(|k| second[j * K + k] - x[k] * weighted[j * K + k]))
            .collect();
    linear(curvature(m, &p), &mut ddelta, true)?;
    let mut foc_error = 0.0_f64;
    let mut tangent_error = 0.0_f64;
    if cov {
        for (f, mat) in m.firms.iter().zip(&matrices) {
            for (jj, &j) in f.iter().enumerate() {
                let lhs: f64 = f
                    .iter()
                    .enumerate()
                    .map(|(ll, &l)| mat[jj * f.len() + ll] * markup[l])
                    .sum();
                foc_error = foc_error.max((lhs - m.shares[j]).abs());
            }
        }
    }
    // At fixed observed shares: M eta=s, c=p-eta, hence dc=M^{-1}(dM)eta.
    // Contract dM with eta at agent/firm level, avoiding K dense dM matrices.
    let mut means = mm(&p, flat(&ddelta), na, K, n, false, false);
    for (i, a) in m.agents.iter().enumerate() {
        for k in 0..K {
            means[i * K + k] += a.a[k] * avgx[i * K + k];
        }
    }
    let mut dc = vec![[0.; K]; n];
    let mut dp = vec![[0.; K]; n];
    let mut parts = [0.; 20];
    let mut dparts = [[0.; K]; 20];
    let mut parts2 = [[0.; 20]; 20];
    for (i, (a, row)) in m.agents.iter().zip(p.chunks(n)).enumerate() {
        let alpha = slopes[i];
        let mean = &means[i * K..(i + 1) * K];
        for (((dp, d), x), &q) in dp.iter_mut().zip(&ddelta).zip(&m.x).zip(row) {
            for k in 0..K {
                dp[k] = q * (d[k] + a.a[k] * x[k] - mean[k]);
            }
        }
        for f in &m.firms {
            let b: f64 = f.iter().map(|&j| row[j] * markup[j]).sum();
            let mut db = [0.; K];
            for &j in f {
                for k in 0..K {
                    db[k] += dp[j][k] * markup[j];
                }
            }
            for &j in f {
                let c = a.w * alpha * (markup[j] - b);
                let z = a.w * alpha * row[j];
                let dcj = &mut dc[j];
                let dpj = &dp[j];
                for k in 0..K {
                    dcj[k] += c * dpj[k] - z * db[k];
                }
                let price = a.w * row[j] * (markup[j] - b);
                for k in 6..9 {
                    dcj[k] += price * a.a[k];
                }
            }
        }
        let mut mass = [0.; 5];
        let mut dm = [[0.; K]; 5];
        mass[4] = row.iter().sum();
        for k in 0..K {
            dm[4][k] = mean[k] * (1. - mass[4]);
        }
        for (pattern, indices) in &m.vehicle_groups {
            if pattern.iter().all(|&x| x == 0.) {
                continue;
            }
            let mut q = 0.;
            let mut dq = [0.; K];
            for &j in indices {
                q += row[j];
                let dpj = &dp[j];
                for k in 0..K {
                    dq[k] += dpj[k];
                }
            }
            for g in 0..4 {
                if pattern[g] != 0. {
                    mass[g] += pattern[g] * q;
                    for k in 0..K {
                        dm[g][k] += pattern[g] * dq[k];
                    }
                }
            }
        }
        // Rewards depend on vehicle type, so combine equal patterns before the
        // second-moment outer product. This also handles overlapping indicators.
        if cov {
            for (pattern, indices) in &m.vehicle_groups {
                let mut values = [0.; 20];
                for r in 0..8 {
                    values[r] = a.z[r / 4] * pattern[r % 4];
                    values[10 + r] = pattern[r % 4];
                }
                values[8] = a.z[2];
                values[9] = a.z[3];
                values[18] = a.z[2];
                values[19] = a.z[3];
                let wp = a.w * indices.iter().map(|&j| row[j]).sum::<f64>();
                for r in 0..20 {
                    if values[r] != 0. {
                        for s in 0..=r {
                            parts2[r][s] += wp * values[r] * values[s];
                        }
                    }
                }
            }
        }
        for r in 0..8 {
            parts[r] += a.w * a.z[r / 4] * mass[r % 4];
            parts[10 + r] += a.w * mass[r % 4];
            for k in 0..K {
                dparts[r][k] += a.w * a.z[r / 4] * dm[r % 4][k];
                dparts[10 + r][k] += a.w * dm[r % 4][k];
            }
        }
        for r in 8..10 {
            parts[r] += a.w * a.z[r - 6] * mass[4];
            parts[10 + r] += a.w * a.z[r - 6];
            for k in 0..K {
                dparts[r][k] += a.w * a.z[r - 6] * dm[4][k];
            }
        }
        if cov {
            let p0 = 1. - mass[4];
            for r in 18..20 {
                for s in 18..=r {
                    parts2[r][s] += a.w * p0 * a.z[r - 16] * a.z[s - 16];
                }
            }
        }
    }
    for (f, mat) in m.firms.iter().zip(matrices) {
        let mut b: Vec<_> = f.iter().map(|&j| dc[j]).collect();
        let original = if cov { Some(mat.clone()) } else { None };
        linear(mat, &mut b, false)?;
        if let Some(mat) = original {
            for (jj, &j) in f.iter().enumerate() {
                for k in 0..K {
                    let lhs: f64 = (0..f.len())
                        .map(|ll| mat[jj * f.len() + ll] * b[ll][k])
                        .sum();
                    tangent_error = tangent_error.max((lhs - dc[j][k]).abs());
                }
            }
        }
        for (&j, v) in f.iter().zip(b) {
            for k in 0..K {
                dc[j][k] = v[k] / costs[j];
            }
        }
    }
    for r in 0..20 {
        for s in 0..r {
            parts2[s][r] = parts2[r][s];
        }
    }
    Ok(Output {
        delta,
        costs,
        ddelta,
        dlogc: dc,
        parts,
        dparts,
        parts2,
        error,
        iterations,
        foc_error,
        tangent_error,
        min_price_slope,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn market_derivatives_and_pricing_foc() {
        let path = std::env::var("PETRIN_DATA").expect("set PETRIN_DATA to stock CSV directory");
        let markets = load(Path::new(&path));
        assert_eq!(markets.len(), 13);
        assert_eq!(markets.iter().map(|m| m.shares.len()).sum::<usize>(), 2407);
        let fitted = std::env::var_os("PETRIN_FIT_TEST").is_some();
        let m = &markets[if fitted { 10 } else { 0 }];
        let n = m.shares.len();
        let t = if fitted {
            [
                0.029801802123276183,
                0.11529370796311342,
                -0.0917304018481841,
                -1.327339514549896,
                -0.1645091462113614,
                1.6193946893487563,
                3.8557239003497528,
                12.059812409477045,
                23.792918352204484,
                0.4230769740256828,
                0.16646103505205842,
                0.1006683693212027,
                0.24574945024768666,
            ]
        } else {
            [
                3.23, 4.43, 0.46, 0.01, 2.58, 4.42, 7.52, 31.13, 34.49, 0.57, 0.28, 0.31, 0.42,
            ]
        };
        let out = eval(m, &t, None, true).unwrap();
        let mut err = [0.0_f64; 3];
        for k in 0..K {
            let h = 1e-5 * t[k].abs().max(1.);
            let mut plus = t;
            plus[k] += h;
            let mut minus = t;
            minus[k] -= h;
            let p = eval(m, &plus, Some(&out.delta), false).unwrap();
            let q = eval(m, &minus, Some(&out.delta), false).unwrap();
            for j in 0..n {
                err[0] =
                    err[0].max(((p.delta[j] - q.delta[j]) / (2. * h) - out.ddelta[j][k]).abs());
                err[1] = err[1]
                    .max(((p.costs[j].ln() - q.costs[j].ln()) / (2. * h) - out.dlogc[j][k]).abs());
            }
            for r in 0..20 {
                err[2] =
                    err[2].max(((p.parts[r] - q.parts[r]) / (2. * h) - out.dparts[r][k]).abs());
            }
        }
        // Independent scalar stable softmax and direct ownership FOC contraction.
        let mut predicted = vec![0.; n];
        let mut foc = vec![0.; n];
        let mut second = [[0.; 20]; 20];
        for a in &m.agents {
            let mut u: Vec<_> = (0..n)
                .map(|j| out.delta[j] + (0..K).map(|k| t[k] * a.a[k] * m.x[j][k]).sum::<f64>())
                .collect();
            let shift = u.iter().copied().fold(0., f64::max);
            for x in &mut u {
                *x = (*x - shift).exp();
            }
            let denominator = (-shift).exp() + u.iter().sum::<f64>();
            for x in &mut u {
                *x /= denominator;
            }
            for choice in 0..=n {
                let mut v = [0.; 20];
                if choice < n {
                    for r in 0..8 {
                        v[r] = a.z[r / 4] * m.x[choice][9 + r % 4];
                        v[10 + r] = m.x[choice][9 + r % 4];
                    }
                    v[8] = a.z[2];
                    v[9] = a.z[3];
                }
                v[18] = a.z[2];
                v[19] = a.z[3];
                let q = if choice < n {
                    u[choice]
                } else {
                    (-shift).exp() / denominator
                };
                for r in 0..20 {
                    for c in 0..20 {
                        second[r][c] += a.w * q * v[r] * v[c];
                    }
                }
            }
            let alpha = (6..9).map(|k| t[k] * a.a[k]).sum::<f64>();
            for j in 0..n {
                predicted[j] += a.w * u[j];
            }
            for f in &m.firms {
                for &j in f {
                    for &l in f {
                        foc[j] += a.w
                            * alpha
                            * u[j]
                            * ((if j == l { 1. } else { 0. }) - u[l])
                            * (m.prices[l] - out.costs[l]);
                    }
                }
            }
        }
        let se = predicted
            .iter()
            .zip(&m.shares)
            .map(|(a, b)| (a - b).abs())
            .fold(0., f64::max);
        let fe = foc
            .iter()
            .zip(&m.shares)
            .map(|(a, b)| (a - b).abs())
            .fold(0., f64::max);
        eprintln!("single market all-coordinate FD max errors delta/logcost/parts={err:?}; shares={se:e}; pricing FOC={fe:e}; inversion={} steps={}",out.error,out.iterations);
        assert!(err[0] < 2e-7 && err[1] < 2e-7 && err[2] < 2e-8);
        assert!(se < 1e-13 && fe < 1e-13);
        let mut ce = 0.0_f64;
        for r in 0..20 {
            for c in 0..20 {
                ce = ce.max((second[r][c] - out.parts2[r][c]).abs());
            }
        }
        eprintln!("independent raw second moments error={ce:e}");
        assert!(ce < 1e-12);
        assert!((out.parts[18] - out.parts2[18][18]).abs() < 1e-13);
        assert!((out.parts[19] - out.parts2[19][19]).abs() < 1e-13);
        assert!(out.dparts[18]
            .iter()
            .chain(&out.dparts[19])
            .all(|&x| x == 0.));
    }
}

#[path = "prices.rs"]
mod prices;
