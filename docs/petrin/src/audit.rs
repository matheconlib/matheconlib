//! Independent diagnostics. Reference inputs are accepted only in this mode.
use super::*;
pub fn prices(s: &Sample, t: &[f64; K], delta: &[f64], prefix: &str) {
    let mut out =
        std::io::BufWriter::new(std::fs::File::create(format!("{prefix}_price.f64")).unwrap());
    let mut products =
        std::io::BufWriter::new(std::fs::File::create(format!("{prefix}_products.csv")).unwrap());
    writeln!(
        products,
        "market,within_market,share,price,own_slope,own_elasticity,cost,markup,margin"
    )
    .unwrap();
    let mut offset = 0;
    let mut worst = 0.0_f64;
    let mut count = 0;
    for m in s.markets.iter() {
        let n = m.shares.len();
        let state = market::solve_market(m, t, Some(&delta[offset..offset + n])).unwrap();
        let (d, err) = state.price_matrix(m);
        worst = worst.max(err);
        for j in 0..n {
            let own = d[j * n + j];
            let price = m.prices[j];
            let c = state.costs[j];
            let share = m.shares[j];
            assert!(own < 0. && c > 0.);
            writeln!(
                products,
                "{},{j},{share},{price},{own},{},{c},{},{}",
                m.year,
                own * price / share,
                price - c,
                (price - c) / price
            )
            .unwrap();
            for k in 0..n {
                let q = d[j * n + k];
                assert!(q.is_finite() && (j == k || q >= 0.));
                out.write_all(&q.to_le_bytes()).unwrap();
                count += 1;
            }
        }
        offset += n;
    }
    assert_eq!(offset, delta.len());
    out.flush().unwrap();
    products.flush().unwrap();
    println!("price_jacobian_entries={count} simultaneous_price_fd_max={worst:.6e}");
    assert!(worst < 1e-9);
}
pub fn check(s: &Sample, point: &str, prefix: &str) {
    let txt = std::fs::read_to_string(point).unwrap();
    let values: Vec<f64> = txt.split_whitespace().map(|w| w.parse().unwrap()).collect();
    let t: [f64; K] = values[..K].try_into().unwrap();
    let m = s.design.a.m;
    let pr = s.design.profile(Mat::new(m, m, values[K..].to_vec()));
    let e = s.evaluate(&pr, &t, None, true).unwrap();
    let a = s.score(&pr, &t, &e.ys[0].x).unwrap();
    let err = |x: &[f64], y: &[f64]| {
        assert_eq!(x.len(), y.len());
        x.iter()
            .zip(y)
            .map(|(u, v)| (u - v).abs())
            .fold(0., f64::max)
    };
    let grad = err(&a.grad, &e.fit.gradient);
    println!(
        "common point forward_obj={:.12} adjoint_obj={:.12} gradient_gap={grad:.6e}",
        e.fit.obj, a.obj
    );
    assert!(grad < 1e-6);
    let inf = s.design.infer(&pr, &e.fit, &e.s_extra);
    let mut id = inf.sensitivity.mul(&e.fit.jac);
    for j in 0..id.n {
        id[(j, j)] += 1.;
    }
    println!("sensitivity_times_G_plus_I_max={:.6e}", norm(&id.x));
    assert!(norm(&id.x) < 1e-6);
    let mut worst = [0.0_f64; 5];
    let mut hessian = Mat::zeros(K, K);
    for k in 0..K {
        let mut l = t;
        let mut r = t;
        let h = 1e-4;
        l[k] -= h;
        r[k] += h;
        // Directly re-invert from the common level, without a derivative predictor.
        let lo = s.evaluate(&pr, &l, Some(&e.ys[0].x), false).unwrap();
        let hi = s.evaluate(&pr, &r, Some(&e.ys[0].x), false).unwrap();
        for i in 0..K {
            hessian[(i, k)] = (hi.fit.gradient[i] - lo.fit.gradient[i]) / (2. * h);
        }
        for j in 0..3 {
            let col = |z: &Evaluation| {
                if j == 2 {
                    z.survey.x.clone()
                } else {
                    z.ys[j].x.clone()
                }
            };
            let jac = if j == 2 { &e.dsurvey } else { &e.dys[j] };
            let l = col(&lo);
            let r = col(&hi);
            for i in 0..l.len() {
                worst[j] = worst[j].max(((r[i] - l[i]) / (2. * h) - jac[(i, k)]).abs());
            }
        }
        worst[3] = worst[3].max(((hi.fit.obj - lo.fit.obj) / (2. * h) - a.grad[k]).abs());
        for (x, v) in [(&l, &lo), (&r, &hi)] {
            let score = s.score(&pr, x, &v.ys[0].x).unwrap();
            worst[4] = worst[4].max(err(&v.fit.gradient, &score.grad));
        }
    }
    let hessian = hessian.sym();
    println!("central half-step=1e-4, all 13 coordinates, delta/log_cost/survey/objective FD and forward-adjoint gradient max errors={worst:?}");
    for (v, limit) in worst.iter().zip([1e-5, 1e-5, 1e-6, 1e-3, 1e-6]) {
        assert!(*v < limit);
    }
    for h in [1e-5, 5e-5, 1e-4] {
        let hh = super::hessian(s, &pr, &t, &e, h);
        println!("Hessian half-step={h:e}, smallest eigenvalue={:.8}, largest entry difference from no-predictor forward h=1e-4: {:.6e}",hh.eigenvalues()[0],err(&hh.x,&hessian.x));
    }
    prices(s, &t, &e.ys[0].x, prefix);
    let updated = inf.s.inverse("audit weighting");
    save(
        &Stage {
            p: pr,
            t,
            e,
            inf,
            hessian,
            updated,
            it: 1,
            calls: 0,
            invalid: 0,
            time: 0.,
        },
        &format!("{prefix}.csv"),
    );
}
