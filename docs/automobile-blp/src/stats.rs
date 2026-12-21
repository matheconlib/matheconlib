//! Native automobile GMM profiling and centered cluster sandwich inference.
//! All public matrices are row-major; derivatives are product-major, 16 columns.
use std::{collections::BTreeMap, fs, path::Path};
const N: usize = 2217;
const M: usize = 31;
const K: usize = 11;
const T: usize = 16;
#[link(name = "Accelerate", kind = "framework")]
extern "C" {
    fn dpotrf_(u: *const u8, n: *const i32, a: *mut f64, lda: *const i32, info: *mut i32);
    fn dposv_(
        u: *const u8,
        n: *const i32,
        nrhs: *const i32,
        a: *mut f64,
        lda: *const i32,
        b: *mut f64,
        ldb: *const i32,
        info: *mut i32,
    );
    fn dgels_(
        t: *const u8,
        m: *const i32,
        n: *const i32,
        nrhs: *const i32,
        a: *mut f64,
        lda: *const i32,
        b: *mut f64,
        ldb: *const i32,
        work: *mut f64,
        lwork: *const i32,
        info: *mut i32,
    );
    fn dgesvd_(
        ju: *const u8,
        jv: *const u8,
        m: *const i32,
        n: *const i32,
        a: *mut f64,
        lda: *const i32,
        s: *mut f64,
        u: *mut f64,
        ldu: *const i32,
        vt: *mut f64,
        ldvt: *const i32,
        work: *mut f64,
        lwork: *const i32,
        info: *mut i32,
    );
}
fn dot(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}
fn finite(x: &[f64], n: usize) {
    assert_eq!(x.len(), n);
    assert!(x.iter().all(|v| v.is_finite()));
}
fn symmetric(w: &[f64], n: usize) -> Vec<f64> {
    finite(w, n * n);
    let mut a = w.to_vec();
    for i in 0..n {
        for j in 0..i {
            assert!(
                (w[i * n + j] - w[j * n + i]).abs() <= 1e-9 + 1e-8 * w[j * n + i].abs(),
                "asymmetric W"
            );
            let v = (w[i * n + j] + w[j * n + i]) / 2.;
            a[i * n + j] = v;
            a[j * n + i] = v;
        }
    }
    a
}
/// LAPACK SVD pseudoinverse, matching scipy.linalg.pinv(..., rtol=1e-15).
fn pinv(a: &[f64], n: usize) -> Vec<f64> {
    finite(a, n * n);
    let dim = n as i32;
    let mut col = vec![0.; n * n];
    for i in 0..n {
        for j in 0..n {
            col[j * n + i] = a[i * n + j];
        }
    }
    let mut s = vec![0.; n];
    let mut u = vec![0.; n * n];
    let mut vt = u.clone();
    let mut work = vec![0.; 8192];
    let mut info = 0;
    unsafe {
        dgesvd_(
            b"A".as_ptr(),
            b"A".as_ptr(),
            &dim,
            &dim,
            col.as_mut_ptr(),
            &dim,
            s.as_mut_ptr(),
            u.as_mut_ptr(),
            &dim,
            vt.as_mut_ptr(),
            &dim,
            work.as_mut_ptr(),
            &(work.len() as i32),
            &mut info,
        )
    };
    assert_eq!(info, 0, "SVD failed");
    let mut out = vec![0.; n * n];
    for k in 0..n {
        if s[k] > s[0] * 1e-15 {
            for i in 0..n {
                for j in 0..n {
                    out[i * n + j] += vt[i * n + k] * u[k * n + j] / s[k];
                }
            }
        }
    }
    out
}
pub struct Design {
    x: Vec<[f64; 5]>,
    xs: Vec<[f64; 6]>,
    zd: Vec<[f64; 13]>,
    zs: Vec<[f64; 18]>,
    groups: Vec<usize>,
    ng: usize,
    a: Vec<f64>,
}
pub struct Profile {
    w: Vec<f64>,
    h: Vec<f64>,
}
pub struct Score {
    pub obj: f64,
    pub coef: Vec<f64>,
    pub moments: Vec<f64>,
    pub r: Vec<f64>,
    pub b: Vec<f64>,
}
impl Design {
    pub fn load(dir: &Path) -> Self {
        let data = fs::read_to_string(dir.join("blp_products.csv")).expect("products CSV");
        assert!(data
            .lines()
            .next()
            .unwrap()
            .starts_with("market_ids,clustering_ids,"));
        let mut rows: Vec<_> = data
            .lines()
            .skip(1)
            .filter(|l| !l.is_empty())
            .map(|l| l.split(',').collect::<Vec<_>>())
            .collect();
        // Same stable market ordering as the native automobile evaluator.
        rows.sort_by_key(|r| r[0].parse::<i32>().unwrap());
        let mut d = Self {
            x: vec![],
            xs: vec![],
            zd: vec![],
            zs: vec![],
            groups: vec![],
            ng: 0,
            a: vec![0.; M * K],
        };
        let mut groups = BTreeMap::new();
        for r in rows {
            assert_eq!(r.len(), 33);
            let f = |i: usize| r[i].parse::<f64>().unwrap();
            let x = [1., f(7), f(8), f(9), f(11)];
            let xs = [1., f(7).ln(), f(8), f(10).ln(), f(11).ln(), f(12)];
            let mut zd = [0.; 13];
            let mut zs = [0.; 18];
            for i in 0..8 {
                zd[i] = f(i + 13);
            }
            zd[8..].copy_from_slice(&x);
            for i in 0..12 {
                zs[i] = f(i + 21);
            }
            zs[12..].copy_from_slice(&xs);
            finite(&zd, 13);
            finite(&zs, 18);
            let next = groups.len();
            let g = *groups.entry(r[1].to_owned()).or_insert(next);
            assert!(!r[1].is_empty());
            d.groups.push(g);
            for i in 0..13 {
                for j in 0..5 {
                    d.a[i * K + j] += zd[i] * x[j] / N as f64;
                }
            }
            for i in 0..18 {
                for j in 0..6 {
                    d.a[(i + 13) * K + j + 5] += zs[i] * xs[j] / N as f64;
                }
            }
            d.x.push(x);
            d.xs.push(xs);
            d.zd.push(zd);
            d.zs.push(zs);
        }
        assert_eq!(d.x.len(), N);
        d.ng = groups.len();
        d
    }
    pub fn initial_weight(&self) -> Vec<f64> {
        let mut a = vec![0.; M * M];
        for p in 0..N {
            for i in 0..13 {
                for j in 0..13 {
                    a[i * M + j] += self.zd[p][i] * self.zd[p][j] / N as f64;
                }
            }
            for i in 0..18 {
                for j in 0..18 {
                    a[(i + 13) * M + j + 13] += self.zs[p][i] * self.zs[p][j] / N as f64;
                }
            }
        }
        let mut inv = vec![0.; M * M];
        for i in 0..M {
            inv[i * M + i] = 1.;
        }
        let mut info = 0;
        unsafe {
            dposv_(
                b"U".as_ptr(),
                &(M as i32),
                &(M as i32),
                a.as_mut_ptr(),
                &(M as i32),
                inv.as_mut_ptr(),
                &(M as i32),
                &mut info,
            )
        };
        assert_eq!(info, 0, "initial weight inverse failed");
        symmetric(&inv, M)
    }
    pub fn profile(&self, w: &[f64]) -> Profile {
        let w = symmetric(w, M);
        let mut u = w.clone();
        let mut info = 0;
        unsafe {
            dpotrf_(
                b"U".as_ptr(),
                &(M as i32),
                u.as_mut_ptr(),
                &(M as i32),
                &mut info,
            )
        };
        assert_eq!(info, 0, "W must be positive definite");
        for j in 0..M {
            for i in j + 1..M {
                u[j * M + i] = 0.;
            }
        }
        let mut a = vec![0.; M * K];
        for j in 0..K {
            for i in 0..M {
                for k in i..M {
                    a[j * M + i] += u[k * M + i] * self.a[k * K + j];
                }
            }
        }
        let mut h = u;
        let mut work = vec![0.; 8192];
        unsafe {
            dgels_(
                b"N".as_ptr(),
                &(M as i32),
                &(K as i32),
                &(M as i32),
                a.as_mut_ptr(),
                &(M as i32),
                h.as_mut_ptr(),
                &(M as i32),
                work.as_mut_ptr(),
                &(work.len() as i32),
                &mut info,
            )
        };
        assert_eq!(info, 0, "profile QR failed");
        Profile { w, h }
    }
    pub fn residuals(&self, delta: &[f64], costs: &[f64], coef: &[f64]) -> (Vec<f64>, Vec<f64>) {
        finite(delta, N);
        finite(costs, N);
        finite(coef, K);
        (
            (0..N)
                .map(|p| delta[p] - dot(&self.x[p], &coef[..5]))
                .collect(),
            (0..N)
                .map(|p| costs[p].max(0.001).ln() - dot(&self.xs[p], &coef[5..]))
                .collect(),
        )
    }
    fn target(&self, d: &[f64], c: &[f64]) -> Vec<f64> {
        let mut g = vec![0.; M];
        for p in 0..N {
            for i in 0..13 {
                g[i] += self.zd[p][i] * d[p] / N as f64;
            }
            for i in 0..18 {
                g[i + 13] += self.zs[p][i] * c[p] / N as f64;
            }
        }
        g
    }
    fn covariance(&self, d: &[f64], c: &[f64], coef: &[f64]) -> Vec<f64> {
        let (xi, om) = self.residuals(d, c, coef);
        let g = self.target(&xi, &om);
        let mut sums = vec![0.; self.ng * M];
        for p in 0..N {
            let off = self.groups[p] * M;
            for i in 0..13 {
                sums[off + i] += self.zd[p][i] * xi[p] - g[i];
            }
            for i in 0..18 {
                sums[off + i + 13] += self.zs[p][i] * om[p] - g[i + 13];
            }
        }
        let mut s = vec![0.; M * M];
        for row in sums.chunks_exact(M) {
            for i in 0..M {
                for j in 0..M {
                    s[i * M + j] += row[i] * row[j] / N as f64;
                }
            }
        }
        s
    }
    pub fn next_weight(&self, delta: &[f64], costs: &[f64], coef: &[f64]) -> Vec<f64> {
        let w = pinv(&self.covariance(delta, costs, coef), M);
        symmetric(&w, M)
    }
    pub fn se(
        &self,
        w: &[f64],
        delta: &[f64],
        costs: &[f64],
        coef: &[f64],
        d_delta: &[f64],
        d_cost: &[f64],
    ) -> Vec<f64> {
        let w = symmetric(w, M);
        finite(d_delta, N * T);
        finite(d_cost, N * T);
        let s = self.covariance(delta, costs, coef);
        let q = T + K;
        let mut d = vec![0.; M * q];
        for p in 0..N {
            for k in 0..T {
                for i in 0..13 {
                    d[i * q + k] += self.zd[p][i] * d_delta[p * T + k] / N as f64;
                }
                if costs[p] > 0.001 {
                    for i in 0..18 {
                        d[(i + 13) * q + k] +=
                            self.zs[p][i] * d_cost[p * T + k] / costs[p] / N as f64;
                    }
                }
            }
        }
        for i in 0..M {
            for k in 0..K {
                d[i * q + T + k] = -self.a[i * K + k];
            }
        }
        let mut dtw = vec![0.; q * M];
        for k in 0..q {
            for j in 0..M {
                for i in 0..M {
                    dtw[k * M + j] += d[i * q + k] * w[i * M + j];
                }
            }
        }
        let mut info = vec![0.; q * q];
        for k in 0..q {
            for l in 0..q {
                for i in 0..M {
                    info[k * q + l] += dtw[k * M + i] * d[i * q + l];
                }
            }
        }
        let inv = pinv(&info, q);
        let mut v = vec![0.; q * M];
        for k in 0..q {
            for i in 0..M {
                for l in 0..q {
                    v[k * M + i] += inv[k * q + l] * dtw[l * M + i];
                }
            }
        }
        (0..q)
            .map(|k| {
                let row = &v[k * M..(k + 1) * M];
                let mut var = 0.;
                for i in 0..M {
                    var += row[i] * dot(&s[i * M..(i + 1) * M], row) / N as f64;
                }
                assert!(
                    var.is_finite() && var >= -1e-10,
                    "invalid clustered covariance"
                );
                var.max(0.).sqrt()
            })
            .collect()
    }
}
impl Profile {
    pub fn eval(&self, design: &Design, delta: &[f64], costs: &[f64]) -> Score {
        finite(delta, N);
        finite(costs, N);
        let logc: Vec<_> = costs.iter().map(|c| c.max(0.001).ln()).collect();
        let target = design.target(delta, &logc);
        let mut coef = vec![0.; K];
        for k in 0..K {
            for i in 0..M {
                coef[k] += self.h[i * M + k] * target[i];
            }
        }
        let (xi, om) = design.residuals(delta, costs, &coef);
        let moments = design.target(&xi, &om);
        let weighted: Vec<_> = (0..M)
            .map(|i| dot(&self.w[i * M..(i + 1) * M], &moments))
            .collect();
        let obj = N as f64 * dot(&moments, &weighted);
        assert!(obj.is_finite());
        let r = (0..N)
            .map(|p| 2. * dot(&design.zd[p], &weighted[..13]))
            .collect();
        let b = (0..N)
            .map(|p| {
                if costs[p] > 0.001 {
                    2. * dot(&design.zs[p], &weighted[13..]) / costs[p]
                } else {
                    0.
                }
            })
            .collect();
        Score {
            obj,
            coef,
            moments,
            r,
            b,
        }
    }
}
