//! The only estimator adapter for the Petrin product panel and the CEX survey.
use crate::{
    dense::Mat,
    gmm::{Design, Equation, Fit, Profile},
    market::{self, Market, Output, K},
    workers::Workers,
};
use std::{
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::Arc,
};
pub const START: [f64; K] = [
    3.23, 4.43, 0.46, 0.01, 2.58, 4.42, 7.52, 31.13, 34.49, 0.57, 0.28, 0.31, 0.42,
];
pub struct Sample {
    pub design: Design,
    pub markets: Arc<[Market]>,
    ranges: Arc<[std::ops::Range<usize>]>,
    pool: OnceCell<Workers>,
    targets: Vec<f64>,
    pub workers: usize,
}
pub struct Evaluation {
    pub fit: Fit,
    pub ys: [Mat; 2],
    pub dys: [Mat; 2],
    pub survey: Mat,
    pub dsurvey: Mat,
    pub s_extra: Mat,
    pub diagnostics: [f64; 6],
    pub iterations: usize,
}
impl Sample {
    pub fn load(data: &Path, workers: usize) -> Self {
        let markets = market::load(data);
        assert_eq!(markets.len(), 13);
        let csv = fs::read_to_string(data.join("petrin_products.csv")).unwrap();
        let mut x = vec![];
        let mut y = vec![];
        let mut z = vec![];
        let mut v = vec![];
        let mut group = vec![];
        let years = markets
            .iter()
            .flat_map(|m| std::iter::repeat_n(m.year, m.shares.len()))
            .collect::<Vec<_>>();
        for (i, line) in csv.lines().skip(1).enumerate() {
            let f = line.split(',').collect::<Vec<_>>();
            let at = |j: usize| f[j].parse::<f64>().unwrap();
            assert_eq!(f.len(), 62);
            assert_eq!(at(0) as u32, years[i]);
            let d = [
                1.,
                at(10),
                at(12),
                at(13),
                at(14),
                at(16),
                at(17),
                at(18),
                at(19),
                at(20),
                at(21),
                at(22),
                at(23),
            ];
            let s = [
                1.,
                at(10).ln(),
                at(11).ln(),
                at(15).ln(),
                at(13),
                at(16),
                at(22),
                at(4),
                at(5),
                at(22) * at(4),
                at(22) * at(5),
                at(6).ln(),
            ];
            x.extend(d);
            y.extend(s);
            z.extend((24..46).map(at));
            z.extend(d);
            v.extend((46..62).map(at));
            v.extend(s);
            group.push(f[1].parse::<usize>().unwrap());
        }
        let n = group.len();
        assert_eq!(n, 2407);
        let ids: BTreeMap<_, _> = group
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .enumerate()
            .map(|(i, id)| (id, i))
            .collect();
        let groups = group.iter().map(|i| ids[i]).collect();
        let design = Design::new(
            vec![
                Equation {
                    x: Mat::new(n, 13, x),
                    z: Mat::new(n, 35, z),
                },
                Equation {
                    x: Mat::new(n, 12, y),
                    z: Mat::new(n, 28, v),
                },
            ],
            groups,
            10,
        );
        assert_eq!(design.clusters, 898);
        let values = fs::read_to_string(data.join("petrin_values.csv")).unwrap();
        let map: BTreeMap<_, _> = values
            .lines()
            .skip(1)
            .map(|l| l.split_once(',').unwrap())
            .collect();
        let mut targets = vec![];
        for d in ["age", "fs"] {
            for c in ["mi", "sw", "su", "pv"] {
                targets.push(map[&format!("E[{d} | {c}]")[..]].parse::<f64>().unwrap());
            }
        }
        for h in ["mid", "high"] {
            targets.push(map[&format!("E[new | {h}]")[..]].parse().unwrap());
        }
        assert!((1..=markets.len()).contains(&workers));
        let mut offset = 0;
        let ranges = markets
            .iter()
            .map(|m| {
                let start = offset;
                offset += m.shares.len();
                start..offset
            })
            .collect();
        Self {
            design,
            markets: markets.into(),
            ranges,
            pool: OnceCell::new(),
            targets,
            workers,
        }
    }
    pub fn check_design(&self, path: &Path) {
        let txt = fs::read_to_string(path).unwrap();
        let mut vals = txt.split_whitespace().map(|s| s.parse::<f64>().unwrap());
        for x in [2407, 13, 12, 35, 28] {
            assert_eq!(vals.next().unwrap(), x as f64);
        }
        let d = &self.design;
        let mut err = 0.0_f64;
        for m in [&d.eq[0].x, &d.eq[1].x, &d.eq[0].z, &d.eq[1].z] {
            for &a in &m.x {
                err = err.max((a - vals.next().unwrap()).abs());
            }
        }
        for &j in &d.groups {
            assert_eq!(j as f64, vals.next().unwrap());
        }
        for &v in &self.targets {
            assert_eq!(v, vals.next().unwrap());
        }
        assert!(vals.next().is_none() && err < 1e-11);
        println!("max design discrepancy {err:e}, clusters and targets exact");
    }
    fn pool(&self) -> &Workers {
        self.pool.get_or_init(|| {
            Workers::new(
                self.workers,
                &self
                    .markets
                    .iter()
                    .map(|m| m.shares.len())
                    .collect::<Vec<_>>(),
            )
        })
    }

    pub fn stop_workers(&mut self) {
        drop(self.pool.take());
    }

    fn run_markets(
        &self,
        t: &[f64; K],
        warm: Option<&[f64]>,
        cov: bool,
    ) -> Result<Vec<Output>, String> {
        let (markets, ranges, t, warm) = (
            self.markets.clone(),
            self.ranges.clone(),
            *t,
            warm.map(Vec::from),
        );
        self.pool().map(move |i| {
            market::eval(
                &markets[i],
                &t,
                warm.as_ref().map(|d| &d[ranges[i].clone()]),
                cov,
            )
        })
    }

    pub fn evaluate(
        &self,
        pr: &Profile,
        t: &[f64; K],
        warm: Option<&[f64]>,
        cov: bool,
    ) -> Result<Evaluation, String> {
        let out = self.run_markets(t, warm, cov)?;
        let n = self.design.n;
        let mut diagnostics = [0., 0., 0., f64::INFINITY, f64::INFINITY, 0.];
        let mut iterations = 0;
        let mut d = vec![];
        let mut c = vec![];
        let mut dd = vec![];
        let mut dc = vec![];
        let mut part = [0.; 20];
        let mut deriv = [[0.; K]; 20];
        let mut second = Mat::zeros(20, 20);
        for m in out {
            iterations += m.iterations;
            for (i, v) in [m.error, m.foc_error, m.tangent_error].iter().enumerate() {
                diagnostics[i] = diagnostics[i].max(*v);
            }
            diagnostics[3] = diagnostics[3].min(m.min_price_slope);
            for &cost in &m.costs {
                diagnostics[4] = diagnostics[4].min(cost);
                c.push(cost.ln());
            }
            d.extend(m.delta);
            dd.extend(m.ddelta.into_iter().flatten());
            dc.extend(m.dlogc.into_iter().flatten());
            for i in 0..20 {
                part[i] += m.parts[i];
                for k in 0..K {
                    deriv[i][k] += m.dparts[i][k];
                }
                if cov {
                    for j in 0..20 {
                        second[(i, j)] += m.parts2[i][j];
                    }
                }
            }
        }
        let ys = [Mat::col(d), Mat::col(c)];
        let dys = [Mat::new(n, K, dd), Mat::new(n, K, dc)];
        let mut survey = Mat::zeros(10, 1);
        let mut dsurvey = Mat::zeros(10, K);
        let mut r = Mat::zeros(10, 20);
        for j in 0..10 {
            let denom = part[10 + j];
            if !(denom > 0.) {
                return Err("empty conditioning event".into());
            }
            let ratio = part[j] / denom;
            survey.x[j] = self.targets[j] - ratio;
            r[(j, j)] = -1. / denom;
            r[(j, j + 10)] = ratio / denom;
            for k in 0..K {
                diagnostics[5] = diagnostics[5].max(deriv[j + 10][k].abs());
                dsurvey[(j, k)] = (ratio * deriv[j + 10][k] - deriv[j][k]) / denom;
            }
        }
        // r is taken at the pooled sums. r * part = 0, so centering cancels exactly.
        // The survey law is the equal mixture of the 13 normalized market laws.
        let s_extra = if cov {
            r.mul(&second)
                .mul(&r.transpose())
                .scale(n as f64 * self.markets.len() as f64 / 29125.)
                .sym()
        } else {
            Mat::zeros(10, 10)
        };
        let fit = self.design.fit(pr, &ys, &dys, &survey, &dsurvey);
        if !(fit.obj.is_finite() && fit.gradient.iter().all(|g| g.is_finite())) {
            return Err("nonfinite GMM".into());
        }
        Ok(Evaluation {
            fit,
            ys,
            dys,
            survey,
            dsurvey,
            s_extra,
            diagnostics,
            iterations,
        })
    }
}

pub struct Score {
    pub obj: f64,
    pub grad: [f64; K],
    pub delta: Vec<f64>,
}
// Only these summaries cross the first barrier. Draw probabilities and firm
// matrices stay with the worker that solved the market.
struct MarketSummary {
    utility: Vec<f64>,
    log_cost: Vec<f64>,
    survey: [f64; 20],
}
struct ScoreWeights {
    pay: Vec<Mat>,
    survey: [f64; 10],
}
impl Sample {
    // Pool the survey numerators and denominators before profiling the IV system.
    fn profile_score(
        &self,
        pr: &Profile,
        rows: Vec<MarketSummary>,
    ) -> Result<((f64, Vec<f64>), ScoreWeights), String> {
        let mut raw = [0.; 20];
        let mut delta = Vec::with_capacity(self.design.n);
        let mut logc = Vec::with_capacity(self.design.n);
        for MarketSummary {
            utility: d,
            log_cost: c,
            survey: v,
        } in rows
        {
            delta.extend(d);
            logc.extend(c);
            for j in 0..20 {
                raw[j] += v[j];
            }
        }
        let mut extra = Mat::zeros(10, 1);
        for r in 0..10 {
            if !(raw[10 + r] > 0.) {
                return Err("empty conditioning event".into());
            }
            extra.x[r] = self.targets[r] - raw[r] / raw[r + 10];
        }
        let ys = [Mat::col(delta), Mat::col(logc)];
        let (_, _, _, wg, obj) = self.design.value(pr, &ys, &extra);
        let mut offset = 0;
        let mut pay = vec![];
        for e in &self.design.eq {
            pay.push(
                e.z.mul(&Mat::col(wg.x[offset..offset + e.z.n].to_vec()))
                    .scale(2.),
            );
            offset += e.z.n;
        }
        let survey =
            std::array::from_fn(|j| -2. * self.design.n as f64 * wg.x[offset + j] / raw[10 + j]);
        let [d, _] = ys;
        Ok(((obj, d.x), ScoreWeights { pay, survey }))
    }

    pub fn score(&self, pr: &Profile, x: &[f64; K], warm: &[f64]) -> Result<Score, String> {
        let (markets, ranges, theta, warm) =
            (self.markets.clone(), self.ranges.clone(), *x, warm.to_vec());
        let (rev_markets, rev_ranges) = (markets.clone(), ranges.clone());
        let ((obj, delta), scores) = self.pool().two_pass(
            move |i| {
                let m = &markets[i];
                let s = market::solve_market(m, &theta, Some(&warm[ranges[i].clone()]))
                    .or_else(|_| market::solve_market(m, &theta, None))?;
                Ok((
                    MarketSummary {
                        utility: s.delta.clone(),
                        log_cost: s.costs.iter().map(|c| c.ln()).collect(),
                        survey: s.survey(m),
                    },
                    s,
                ))
            },
            |rows| self.profile_score(pr, rows),
            move |i, s, ScoreWeights { pay, survey }| {
                let r = rev_ranges[i].clone();
                s.score(&rev_markets[i], &pay[0].x[r.clone()], &pay[1].x[r], survey)
            },
        )?;
        let mut grad = [0.; K];
        for g in scores {
            for k in 0..K {
                grad[k] += g[k];
            }
        }
        if !(obj.is_finite() && grad.iter().all(|v| v.is_finite())) {
            return Err("nonfinite adjoint".into());
        }
        Ok(Score { obj, grad, delta })
    }
}
