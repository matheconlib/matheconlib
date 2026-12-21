//! Paired-equation IV profile and clustered sandwich.
//! Extra moments have their own covariance block, independent of product clusters.
use crate::dense::{dot, Mat};
pub struct Equation {
    pub x: Mat,
    pub z: Mat,
}
pub struct Design {
    pub eq: Vec<Equation>,
    pub groups: Vec<usize>,
    pub n: usize,
    pub clusters: usize,
    pub a: Mat,
    pub macro_rows: usize,
}
pub struct Profile {
    pub w: Mat,
    left: Mat,
}
pub struct Fit {
    pub obj: f64,
    pub gradient: Vec<f64>,
    pub coef: Vec<f64>,
    pub residuals: Vec<Mat>,
    pub g: Mat,
    pub jac: Mat,
}
pub struct Inference {
    pub s: Mat,
    pub v: Mat,
    pub se: Vec<f64>,
    pub sensitivity: Mat,
}
impl Design {
    pub fn new(eq: Vec<Equation>, groups: Vec<usize>, extra: usize) -> Self {
        let n = groups.len();
        let clusters = 1 + *groups.iter().max().unwrap();
        let macro_rows = eq.iter().map(|e| e.z.n).sum::<usize>();
        let mut a = Mat::zeros(macro_rows + extra, eq.iter().map(|e| e.x.n).sum());
        let (mut i, mut j) = (0, 0);
        for e in &eq {
            assert_eq!((e.x.m, e.z.m), (n, n));
            a.add_block(i, j, &e.z.cross(&e.x).scale(1. / n as f64));
            i += e.z.n;
            j += e.x.n;
        }
        Self {
            eq,
            groups,
            n,
            clusters,
            a,
            macro_rows,
        }
    }
    pub fn pilot(&self) -> Mat {
        let mut w = Mat::zeros(self.a.m, self.a.m);
        let mut i = 0;
        for e in &self.eq {
            w.add_block(
                i,
                i,
                &e.z.cross(&e.z)
                    .scale(1. / self.n as f64)
                    .inverse("pilot IV"),
            );
            i += e.z.n;
        }
        w
    }
    pub fn profile(&self, w: Mat) -> Profile {
        let atw = self.a.cross(&w);
        let left = atw.mul(&self.a).solve(&atw, "linear IV");
        Profile { w, left }
    }
    pub fn value(
        &self,
        pr: &Profile,
        ys: &[Mat],
        extra: &Mat,
    ) -> (Vec<f64>, Vec<Mat>, Mat, Mat, f64) {
        let n = self.n as f64;
        let m = self.a.m;
        assert_eq!(ys.len(), self.eq.len());
        assert_eq!(extra.m + self.macro_rows, m);
        let mut g = Mat::zeros(m, 1);
        let mut i = 0;
        for (e, y) in self.eq.iter().zip(ys) {
            g.add_block(i, 0, &e.z.cross(y).scale(1. / n));
            i += e.z.n;
        }
        g.add_block(i, 0, extra);
        // One refinement on the profiled residual avoids numerical violations
        // of the normal equations when the instruments are badly scaled.
        let mut b = pr.left.mul(&g);
        let mut residual = self.a.mul(&b).scale(-1.);
        residual.add_block(0, 0, &g);
        b.add_block(0, 0, &pr.left.mul(&residual));
        let coef = b.x;
        let mut residuals = vec![];
        let mut j = 0;
        i = 0;
        for (e, y) in self.eq.iter().zip(ys) {
            let b = Mat::col(coef[j..j + e.x.n].to_vec());
            let mut u = e.x.mul(&b).scale(-1.);
            u.add_block(0, 0, y);
            g.x[i..i + e.z.n].copy_from_slice(&e.z.cross(&u).scale(1. / n).x);

            j += e.x.n;
            i += e.z.n;
            residuals.push(u);
        }
        let wg = pr.w.mul(&g);
        let obj = n * dot(&wg.x, &g.x);

        (coef, residuals, g, wg, obj)
    }
    pub fn fit(&self, pr: &Profile, ys: &[Mat], dys: &[Mat], extra: &Mat, dextra: &Mat) -> Fit {
        let n = self.n as f64;
        let k = dextra.n;
        let m = self.a.m;

        let (coef, residuals, g, wg, obj) = self.value(pr, ys, extra);
        let mut jac = Mat::zeros(m, k + self.a.n);
        let mut i = 0;
        for (e, dy) in self.eq.iter().zip(dys) {
            jac.add_block(i, 0, &e.z.cross(dy).scale(1. / n));
            i += e.z.n;
        }
        jac.add_block(i, 0, dextra);
        jac.add_block(0, k, &self.a.clone().scale(-1.));
        // IV normal equations remove the profiled linear response from the criterion derivative.
        let gradient = jac.cross(&wg).scale(2. * n).x[..k].to_vec();
        Fit {
            obj,
            gradient,
            coef,
            residuals,
            g,
            jac,
        }
    }
    pub fn infer(&self, pr: &Profile, e: &Fit, s_extra: &Mat) -> Inference {
        let n = self.n as f64;
        let mut scores = Mat::zeros(self.clusters, self.macro_rows);
        let mut offset = 0;
        for (eq, u) in self.eq.iter().zip(&e.residuals) {
            for (i, &c) in self.groups.iter().enumerate() {
                for j in 0..eq.z.n {
                    scores[(c, offset + j)] += u.x[i] * eq.z[(i, j)] - e.g.x[offset + j];
                }
            }
            offset += eq.z.n;
        }
        let mut s = Mat::zeros(self.a.m, self.a.m);
        s.add_block(0, 0, &scores.cross(&scores).scale(1. / n));
        s.add_block(offset, offset, s_extra);
        let gw = e.jac.cross(&pr.w);
        let mut sensitivity = gw.mul(&e.jac).solve(&gw, "joint bread").scale(-1.);
        let mut defect = sensitivity.mul(&e.jac);
        for i in 0..defect.n {
            defect[(i, i)] += 1.;
        }
        sensitivity.add_block(0, 0, &defect.mul(&sensitivity));
        let v = sensitivity.mul(&s).mul(&sensitivity.transpose()).sym();
        let se = (0..v.n).map(|j| (v[(j, j)] / n).sqrt()).collect::<Vec<_>>();
        assert!(se.iter().all(|x| x.is_finite() && *x > 0.));
        Inference {
            s,
            v,
            se,
            sensitivity,
        }
    }
}
