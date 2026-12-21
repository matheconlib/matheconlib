//! Separate fixed-point comparison; no estimator changes.
#![allow(dead_code)]
mod dense;
mod gmm;
mod market;
mod petrin;
mod workers;
use std::{io::Write, path::Path, time::Instant};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let workers = std::env::var("PETRIN_WORKERS").map_or(1, |n| n.parse().unwrap());
    let s = petrin::Sample::load(Path::new(&a[1]), workers);
    let v: Vec<f64> = std::fs::read_to_string(&a[2])
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    let pr = s.design.profile(dense::Mat::new(73, 73, v[91..].to_vec()));
    // Upstream default delta_behavior='first': the same logit start every time.
    let warm: Vec<f64> = s
        .markets
        .iter()
        .flat_map(|m| {
            let outside = 1. - m.shares.iter().sum::<f64>();
            m.shares.iter().map(move |x| (x / outside).ln())
        })
        .collect();
    let mut f = std::io::BufWriter::new(std::fs::File::create(&a[3]).unwrap());
    for i in 0..7 {
        let t: [f64; 13] = v[13 * i..13 * (i + 1)].try_into().unwrap();
        let start = Instant::now();
        let score = s.score(&pr, &t, &warm).unwrap();
        let seconds = start.elapsed().as_secs_f64();
        // Untimed independent full-Jacobian evaluation also records recovered costs.
        let full = s.evaluate(&pr, &t, Some(&warm), false).unwrap();
        let mut row = vec![i as f64, seconds, score.obj];
        row.extend(score.grad);
        row.push(full.fit.obj);
        row.extend(&full.fit.gradient);
        row.extend(&score.delta);
        row.extend(&full.ys[1].x);
        row.extend(&full.fit.g.x);
        row.extend(&full.fit.jac.x);
        row.extend(&full.fit.coef);
        for (j, x) in row.iter().enumerate() {
            if j > 0 {
                write!(f, ",").unwrap();
            }
            write!(f, "{x:.17e}").unwrap();
        }
        writeln!(f).unwrap();
        eprintln!("point={i} seconds={seconds:.6} objective={:.12}", score.obj);
    }
}
