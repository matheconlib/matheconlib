// Finite-draw shares and utility inversion. Each row is rescaled once per trial.
use std::{env, fs, path::Path, time::Instant};
const TOL: f64 = 9e-13;
#[link(name = "Accelerate", kind = "framework")]
extern "C" {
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
fn sup(a: &[f64], b: &[f64]) -> f64 {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .map(|(u, v)| {
            let t = (u - v).abs();
            assert!(t.is_finite());
            t
        })
        .fold(0., f64::max)
}
struct Product {
    x: [f64; 5],
    p: f64,
    s: f64,
}
struct Agent {
    v: [f64; 5],
    y: f64,
    w: f64,
}
struct Market {
    products: Vec<Product>,
    agents: Vec<Agent>,
}
fn data(dir: &Path) -> Vec<Market> {
    let mut ms: Vec<_> = (0..20)
        .map(|_| Market {
            products: vec![],
            agents: vec![],
        })
        .collect();
    for line in fs::read_to_string(dir.join("blp_products.csv"))
        .unwrap()
        .lines()
        .skip(1)
    {
        let row: Vec<_> = line.split(',').collect();
        let y = row[0].parse::<usize>().unwrap() - 1971;
        let f = |i: usize| row[i].parse::<f64>().unwrap();
        ms[y].products.push(Product {
            x: [1., f(7), f(8), f(9), f(11)],
            p: f(6),
            s: f(5),
        });
    }
    for line in fs::read_to_string(dir.join("blp_agents.csv"))
        .unwrap()
        .lines()
        .skip(1)
    {
        let row: Vec<f64> = line.split(',').map(|s| s.parse().unwrap()).collect();
        ms[row[0] as usize - 1971].agents.push(Agent {
            v: row[2..7].try_into().unwrap(),
            y: row[7],
            w: row[1],
        });
    }
    assert_eq!(ms.iter().map(|m| m.products.len()).sum::<usize>(), 2217);
    let draws = ms[0].agents.len();
    assert!(matches!(draws, 200 | 512 | 4096));
    for m in &ms {
        assert_eq!(m.agents.len(), draws);
        assert!(m.agents.iter().all(|x| x.y > 0. && x.w > 0.));
        let mass = m.agents.iter().map(|a| a.w).sum::<f64>();
        assert!(mass.is_finite());
        if draws == 200 {
            assert!((mass - 0.15407041388014).abs() < 1e-12);
        }
        assert!(m.products.iter().map(|p| p.s).sum::<f64>() < mass);
    }
    ms
}
fn offsets(m: &Market, t: &[f64; 16]) -> Vec<f64> {
    let mut v = Vec::with_capacity(m.products.len() * m.agents.len());
    for a in &m.agents {
        let mut l = [0.; 5];
        let mut idx = 0;
        for (k, r) in l.iter_mut().enumerate() {
            for h in 0..=k {
                *r += t[idx] * a.v[h];
                idx += 1;
            }
        }
        let slope = t[15] / a.y;
        for p in &m.products {
            v.push(dot(&l, &p.x) - slope * p.p)
        }
    }
    v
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
fn eval(table: &Table, d: &[f64], w: &[f64], log_target: &[f64]) -> Option<Value> {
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
    prep: f64,
    solve: f64,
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
) -> (Vec<f64>, Value) {
    let n = d.len();
    let mut v = eval(table, &d, w, log_target).unwrap();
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
            return (d, v);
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
                if let Some(trial) = eval(table, &cand, w, log_target) {
                    if trial.loss < v.loss {
                        next = Some(trial);
                        break 'mode;
                    }
                }
                factor *= 0.5;
            }
        }
        let u = next.unwrap_or_else(|| panic!("No descent at {step}, residual {}", v.loss));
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
    panic!("Convergence limit exceeded")
}
// Independent scalar logit readback. No prepared matrix or BLAS is reused.
fn audit(m: &Market, t: &[f64; 16], d: &[f64]) -> (f64, f64, Vec<f64>) {
    let mut a = vec![0.; d.len()];
    let mut overlap = vec![0.; d.len()];
    let mut u = vec![0.; d.len()];
    for r in &m.agents {
        let mut mx = 0_f64;
        for (j, p) in m.products.iter().enumerate() {
            let mut k = 0;
            let mut val = d[j] - t[15] * p.p / r.y;
            for h in 0..5 {
                for l in 0..=h {
                    val += p.x[h] * t[k] * r.v[l];
                    k += 1;
                }
            }
            mx = mx.max(val);
            u[j] = val;
        }
        let mut den = (-mx).exp();
        for x in &mut u {
            *x = (*x - mx).exp();
            den += *x
        }
        let p0 = (-mx).exp() / den;
        for j in 0..d.len() {
            let s = r.w * u[j] / den;
            a[j] += s;
            overlap[j] += s * p0;
        }
    }
    let residual = a
        .iter()
        .zip(&m.products)
        .map(|(a, p)| {
            let r = (a / p.s).ln().abs();
            assert!(r.is_finite());
            r
        })
        .fold(0., f64::max);
    let mut rho = 0_f64;
    for j in 0..d.len() {
        assert!(overlap[j] > 0.);
        rho = rho.max((a[j] - m.products[j].s).abs() / overlap[j]);
    }
    (residual, rho, a)
}
struct Cache {
    d: Vec<f64>,
    b: Vec<f64>,
    w: Vec<f64>,
    log_s: Vec<f64>,
}
impl Cache {
    fn init(m: &Market) -> Self {
        let outside = 1. - m.products.iter().map(|p| p.s).sum::<f64>();
        Self {
            d: m.products.iter().map(|p| (p.s / outside).ln()).collect(),
            b: eye(m.products.len()),
            w: m.agents.iter().map(|a| a.w).collect(),
            log_s: m.products.iter().map(|p| p.s.ln()).collect(),
        }
    }
}
