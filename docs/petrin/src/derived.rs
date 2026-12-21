//! Post-fit delta-method standard errors for product-level pricing outputs.
//! The share, price and draws are held fixed. Only parameter uncertainty enters.
include!("market.rs");
use std::io::{BufWriter, Write};

fn own(s: &State, m: &Market) -> Vec<f64> {
    let n = m.prices.len();
    let mut r = vec![0.; n];
    for ((a, &alpha), p) in m.agents.iter().zip(&s.slopes).zip(s.p.chunks_exact(n)) {
        for j in 0..n {
            r[j] -= a.w * alpha * p[j] * (1. - p[j]);
        }
    }
    for j in 0..n {
        r[j] *= m.prices[j] / m.shares[j];
    }
    r
}
fn gradients(s: &State, m: &Market, d: &[[f64; K]]) -> Vec<[f64; K]> {
    let n = m.prices.len();
    let mut r = vec![[0.; K]; n];
    for ((a, &alpha), p) in m.agents.iter().zip(&s.slopes).zip(s.p.chunks_exact(n)) {
        let mut avg = [0.; K];
        for j in 0..n {
            for k in 0..K {
                avg[k] += p[j] * (d[j][k] + a.a[k] * m.x[j][k]);
            }
        }
        for j in 0..n {
            for k in 0..K {
                let dq = p[j] * (d[j][k] + a.a[k] * m.x[j][k] - avg[k]);
                let da = if (6..9).contains(&k) { a.a[k] } else { 0. };
                r[j][k] -= a.w * (da * p[j] * (1. - p[j]) + alpha * (1. - 2. * p[j]) * dq);
            }
        }
    }
    for j in 0..n {
        for x in &mut r[j] {
            *x *= m.prices[j] / m.shares[j];
        }
    }
    r
}
fn se(d: &[f64; K], v: &[f64], n: usize) -> f64 {
    let mut sum = 0.;
    for i in 0..K {
        for j in 0..K {
            sum += d[i] * v[38 * i + j] * d[j];
        }
    }
    assert!(sum >= 0. && sum.is_finite());
    (sum / n as f64).sqrt()
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4, "derived DATA STAGE2_CSV OUTPUT_CSV");
    let markets = load(Path::new(&args[1]));
    let fit = fs::read_to_string(&args[2]).unwrap();
    let get = |field: &str| {
        fit.lines()
            .find_map(|l| {
                let (k, r) = l.split_once(',')?;
                (k == field).then(|| {
                    r.split(',')
                        .map(|s| s.parse::<f64>().unwrap())
                        .collect::<Vec<_>>()
                })
            })
            .unwrap()
    };
    let t: [f64; K] = get("theta").try_into().unwrap();
    let v = get("parameter_covariances");
    assert_eq!(v.len(), 38 * 38);
    let delta = get("delta");
    let d = get("xi_by_theta_jacobian");
    let dc = get("omega_by_theta_jacobian");
    let n = delta.len();
    assert_eq!(n, 2407);
    assert_eq!((d.len(), dc.len()), (n * K, n * K));
    let mut file = BufWriter::new(fs::File::create(&args[3]).unwrap());
    writeln!(file,"year,within_market,own_elasticity,elasticity_se,cost,cost_se,markup,markup_se,margin,margin_se").unwrap();
    let mut offset = 0;
    let mut err = 0.0_f64;
    for m in &markets {
        let jn = m.shares.len();
        let start = &delta[offset..offset + jn];
        let u = solve_market(m, &t, Some(start)).unwrap();
        let dd: Vec<[f64; K]> = d[offset * K..(offset + jn) * K]
            .chunks_exact(K)
            .map(|r| r.try_into().unwrap())
            .collect();
        let grad = gradients(&u, m, &dd);
        let e = own(&u, m);
        let h = 1e-5;
        for k in 0..K {
            let mut a = t;
            let mut b = t;
            a[k] -= h;
            b[k] += h;
            let lo = own(&solve_market(m, &a, Some(start)).unwrap(), m);
            let hi = own(&solve_market(m, &b, Some(start)).unwrap(), m);
            for j in 0..jn {
                err = err.max(((hi[j] - lo[j]) / (2. * h) - grad[j][k]).abs());
            }
        }
        for j in 0..jn {
            let l = (offset + j) * K;
            let g: &[f64; K] = dc[l..l + K].try_into().unwrap();
            let c = u.costs[j];
            let p = m.prices[j];
            let sc = c * se(g, &v, n);
            let se_e = se(&grad[j], &v, n);
            writeln!(
                file,
                "{},{j},{},{se_e},{c},{sc},{},{sc},{},{}",
                m.year,
                e[j],
                p - c,
                (p - c) / p,
                sc / p
            )
            .unwrap();
        }
        offset += jn;
    }
    assert_eq!(offset, n);
    file.flush().unwrap();
    println!(
        "elasticity derivative FD half-step=1e-5 entries={} max_abs_error={err:e}",
        offset * K
    );
    assert!(err < 1e-5);
}
