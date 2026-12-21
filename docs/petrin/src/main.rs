//! Standalone estimation from the three distributed Petrin CSVs.
mod audit;
mod bfgs;
mod dense;
mod gmm;
mod market;
mod petrin;
mod workers;
use dense::{norm, Mat};
use gmm::{Inference, Profile};
use market::K;
use petrin::{Evaluation, Sample, START};
use std::{io::Write, path::Path, time::Instant};
struct Stage {
    p: Profile,
    t: [f64; K],
    e: Evaluation,
    inf: Inference,
    hessian: Mat,
    updated: Mat,
    it: usize,
    calls: usize,
    invalid: usize,
    time: f64,
}
fn predict(e: &Evaluation, t: &[f64; K], x: &[f64; K]) -> Vec<f64> {
    let mut d = e.ys[0].x.clone();
    for (v, co) in d.iter_mut().zip(e.dys[0].x.chunks_exact(K)) {
        for k in 0..K {
            *v += co[k] * (x[k] - t[k]);
        }
    }
    d
}
fn run(
    s: &Sample,
    p: &Profile,
    t: &[f64; K],
    base: Option<(&Evaluation, &[f64; K])>,
    cov: bool,
) -> Result<Evaluation, String> {
    let init = base.map(|(e, b)| predict(e, b, t));
    let r = s.evaluate(p, t, init.as_deref(), cov);
    if r.is_err() && init.is_some() {
        return s.evaluate(p, t, None, cov);
    }
    r
}
// Only the optional curvature diagnostic uses differences. Both scores and the
// clustered sandwich use analytical Jacobians, with the GMM weight held fixed.
fn hessian(s: &Sample, p: &Profile, t: &[f64; K], e: &Evaluation, h: f64) -> Mat {
    let mut a = Mat::zeros(K, K);
    for j in 0..K {
        let mut l = *t;
        let mut r = *t;
        l[j] -= h;
        r[j] += h;
        let lo = s.score(p, &l, &predict(e, t, &l)).unwrap();
        let hi = s.score(p, &r, &predict(e, t, &r)).unwrap();
        for i in 0..K {
            a[(i, j)] = (hi.grad[i] - lo.grad[i]) / (2. * h);
        }
    }
    a.sym()
}
fn stage(s: &Sample, prev: Option<&Stage>, dh: f64) -> Stage {
    let start = Instant::now();
    let w = prev.map_or_else(|| s.design.pilot(), |st| st.updated.clone());
    let p = s.design.profile(w);
    let mut t = prev.map_or(START, |st| st.t);
    let mut it = 0;
    let mut calls = 1;
    let mut invalid = 0;
    let mut recent = None;
    let mut delta: Option<Vec<f64>> = None;
    let forward = std::env::var_os("FULL_FORWARD").is_some();
    if let Some(old) = prev {
        let opt = bfgs::minimize(t, |x| {
            if !forward {
                let next = s.score(&p, x, delta.as_deref().unwrap_or(&old.e.ys[0].x))?;
                delta = Some(next.delta);
                return Ok((next.obj, next.grad));
            }
            let base = recent
                .as_ref()
                .map(|(e, b)| (e, b))
                .unwrap_or((&old.e, &old.t));
            let e = run(s, &p, x, Some(base), false)?;
            let f = e.fit.obj;
            let g = e.fit.gradient.as_slice().try_into().unwrap();
            recent = Some((e, *x));
            Ok((f, g))
        })
        .unwrap();
        t = opt.point;
        it = opt.it;
        calls += opt.calls;
        invalid = opt.invalid;
    }
    let e = if let Some(d) = delta {
        s.evaluate(&p, &t, Some(&d), true).unwrap()
    } else {
        run(s, &p, &t, recent.as_ref().map(|(e, b)| (e, b)), true).unwrap()
    };
    let inf = s.design.infer(&p, &e.fit, &e.s_extra);
    let updated = inf.s.inverse("updated moment covariance");
    let hessian = if prev.is_some() {
        hessian(s, &p, &t, &e, dh)
    } else {
        Mat::zeros(K, K)
    };
    let time = start.elapsed().as_secs_f64();
    if prev.is_some() {
        assert!(norm(&e.fit.gradient) <= 1e-4, "post-fit gradient too large");
    }
    eprintln!("stage objective={:.12} gradient={:.6e} time={time:.4} counts={it}/{calls} invalid={invalid} residuals={:?} steps={} theta={t:?}",e.fit.obj,norm(&e.fit.gradient),e.diagnostics,e.iterations);
    Stage {
        p,
        t,
        e,
        inf,
        hessian,
        updated,
        it,
        calls,
        invalid,
        time,
    }
}
fn save(st: &Stage, path: &str) {
    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    let mut row = |name: &str, x: &[f64]| {
        write!(f, "{name}").unwrap();
        for &v in x {
            assert!(v.is_finite());
            write!(f, ",{v:.17e}").unwrap();
        }
        writeln!(f).unwrap();
    };
    let e = &st.e;
    let fit = &e.fit;
    row("theta", &st.t);
    row("beta", &fit.coef[..13]);
    row("gamma", &fit.coef[13..]);
    row("delta", &e.ys[0].x);
    row("tilde_costs", &e.ys[1].x);
    row("xi", &fit.residuals[0].x);
    row("omega", &fit.residuals[1].x);
    row("xi_by_theta_jacobian", &e.dys[0].x);
    row("omega_by_theta_jacobian", &e.dys[1].x);
    row("micro", &e.survey.x);
    row("micro_by_theta_jacobian", &e.dsurvey.x);
    row("moments", &fit.g.x);
    row("moments_jacobian", &fit.jac.x);
    row("gradient", &fit.gradient);
    row("objective", &[fit.obj]);
    row("moments_covariances", &st.inf.s.x);
    row("W", &st.p.w.x);
    row("updated_W", &st.updated.x);
    row("parameter_covariances", &st.inf.v.x);
    row("parameter_sensitivity", &st.inf.sensitivity.x);
    row("se", &st.inf.se);
    row("diagnostics", &e.diagnostics);
    if st.it > 0 {
        row("hessian", &st.hessian.x);
        row("eigenvalues", &st.hessian.eigenvalues());
    }
    row(
        "stats",
        &[st.time, st.it as f64, st.calls as f64, st.invalid as f64],
    );
    f.flush().unwrap();
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert!(
        args.len() >= 4,
        "fit DATA OUTPUT_PREFIX WORKERS [half-step]"
    );
    let mut sample = Sample::load(Path::new(&args[1]), args[3].parse().unwrap());
    if let Ok(path) = std::env::var("CHECK_DESIGN") {
        sample.check_design(Path::new(&path));
    }
    if let Ok(point) = std::env::var("AUDIT_POINT") {
        audit::check(&sample, &point, &args[2]);
        return;
    }
    let dh = args
        .get(4)
        .map_or(f64::EPSILON.sqrt() / 2., |x| x.parse::<f64>().unwrap());
    assert!(dh > 0.);
    let start = Instant::now();
    let pilot = stage(&sample, None, dh);
    let first = stage(&sample, Some(&pilot), dh);
    let final_fit = stage(&sample, Some(&first), dh);
    sample.stop_workers();
    let seconds = start.elapsed().as_secs_f64();
    println!("workers={} h={dh:.4e} solve_seconds={seconds:.9} final_objective={:.12} max_gradient={:.6e} minimum_hessian_eigenvalue={:.6e}",sample.workers,final_fit.e.fit.obj,norm(&final_fit.e.fit.gradient),final_fit.hessian.eigenvalues()[0]);
    audit::prices(&sample, &final_fit.t, &final_fit.e.ys[0].x, &args[2]);
    for (i, st) in [pilot, first, final_fit].iter().enumerate() {
        save(st, &format!("{}{i}.csv", args[2]));
    }
}
