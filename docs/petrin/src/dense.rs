//! Dense row-major matrix kernels used by the GMM estimator.
use std::ops::{Index, IndexMut};
#[link(name = "Accelerate", kind = "framework")]
extern "C" {
    fn cblas_dgemm(
        o: i32,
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
    fn dsyev_(
        jobz: *const u8,
        uplo: *const u8,
        n: *const i32,
        a: *mut f64,
        lda: *const i32,
        w: *mut f64,
        work: *mut f64,
        lwork: *const i32,
        info: *mut i32,
    );
}
#[derive(Clone)]
pub struct Mat {
    pub m: usize,
    pub n: usize,
    pub x: Vec<f64>,
}
impl Index<(usize, usize)> for Mat {
    type Output = f64;
    fn index(&self, (i, j): (usize, usize)) -> &f64 {
        &self.x[i * self.n + j]
    }
}
impl IndexMut<(usize, usize)> for Mat {
    fn index_mut(&mut self, (i, j): (usize, usize)) -> &mut f64 {
        &mut self.x[i * self.n + j]
    }
}
impl Mat {
    pub fn new(m: usize, n: usize, x: Vec<f64>) -> Self {
        assert!(
            m > 0 && n > 0 && m.checked_mul(n) == Some(x.len()) && x.len() <= i32::MAX as usize
        );
        Self { m, n, x }
    }
    pub fn zeros(m: usize, n: usize) -> Self {
        Self::new(m, n, vec![0.; m * n])
    }
    pub fn col(x: Vec<f64>) -> Self {
        Self::new(x.len(), 1, x)
    }
    pub fn transpose(&self) -> Self {
        let mut b = Self::zeros(self.n, self.m);
        for i in 0..self.m {
            for j in 0..self.n {
                b[(j, i)] = self[(i, j)];
            }
        }
        b
    }
    pub fn scale(mut self, a: f64) -> Self {
        for v in &mut self.x {
            *v *= a;
        }
        self
    }
    pub fn add_block(&mut self, i: usize, j: usize, x: &Self) {
        assert!(i + x.m <= self.m && j + x.n <= self.n);
        for row in 0..x.m {
            for col in 0..x.n {
                self[(i + row, j + col)] += x[(row, col)];
            }
        }
    }
    fn gemm(&self, rhs: &Self, trans: bool) -> Self {
        let (m, k) = if trans {
            (self.n, self.m)
        } else {
            (self.m, self.n)
        };
        assert_eq!(k, rhs.m);
        let n = rhs.n;
        let mut out = Self::zeros(m, n);
        assert_eq!(self.x.len(), self.m * self.n);
        assert_eq!(rhs.x.len(), rhs.m * rhs.n);
        unsafe {
            cblas_dgemm(
                101,
                if trans { 112 } else { 111 },
                111,
                m as i32,
                n as i32,
                k as i32,
                1.,
                self.x.as_ptr(),
                self.n as i32,
                rhs.x.as_ptr(),
                n as i32,
                0.,
                out.x.as_mut_ptr(),
                n as i32,
            )
        }
        out
    }
    pub fn mul(&self, rhs: &Self) -> Self {
        self.gemm(rhs, false)
    }
    pub fn cross(&self, rhs: &Self) -> Self {
        self.gemm(rhs, true)
    }
    pub fn sym(mut self) -> Self {
        assert_eq!(self.m, self.n);
        for i in 0..self.n {
            for j in 0..i {
                let f = 0.5 * (self[(i, j)] + self[(j, i)]);
                self[(i, j)] = f;
                self[(j, i)] = f;
            }
        }
        self
    }

    pub fn eigenvalues(&self) -> Vec<f64> {
        assert_eq!(self.m, self.n);
        let n = self.n as i32;
        let mut a = self.x.clone();
        let mut w = vec![0.; self.n];
        let l = 64 * n;
        let mut work = vec![0.; l as usize];
        let mut info = 0;
        unsafe {
            dsyev_(
                &b'N',
                &b'L',
                &n,
                a.as_mut_ptr(),
                &n,
                w.as_mut_ptr(),
                work.as_mut_ptr(),
                &l,
                &mut info,
            )
        }
        assert_eq!(info, 0);
        w
    }
    // Explicitly require full rank. No regularization, column deletion or fallback.
    pub fn inverse(&self, name: &str) -> Self {
        let mut eye = Self::zeros(self.n, self.n);
        for i in 0..self.n {
            eye[(i, i)] = 1.;
        }
        self.solve(&eye, name).sym()
    }
    pub fn solve(&self, rhs: &Self, name: &str) -> Self {
        extern "C" {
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
        }
        let a = self.clone().sym();
        let n = self.n;
        let d = n as i32;
        let s = a.eigenvalues();
        let tol = f64::EPSILON * d as f64 * s[n - 1];
        let rank = s.iter().filter(|&&v| v > tol).count();
        eprintln!("{name}: rank={rank}/{n}, condition={:.4e}", s[n - 1] / s[0]);
        assert_eq!(rank, n, "rank deficient {name} at reference cutoff");
        let mut c = a;
        assert_eq!(n, rhs.m);
        let mut b = rhs.transpose();
        let mut info = 0;
        unsafe {
            dposv_(
                &b'L',
                &d,
                &(rhs.n as i32),
                c.x.as_mut_ptr(),
                &d,
                b.x.as_mut_ptr(),
                &d,
                &mut info,
            )
        }
        assert_eq!(info, 0, "nonpositive {name}");
        b.transpose()
    }
}
pub fn dot(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}
pub fn norm(x: &[f64]) -> f64 {
    x.iter().map(|a| a.abs()).fold(0., f64::max)
}
#[test]
fn inverse_non_diagonal() {
    let a = Mat::new(2, 2, vec![2., 1., 1., 3.]);
    let x = a.inverse("unit").mul(&Mat::col(vec![5., 5.]));
    assert!((x.x[0] - 2.).abs() + (x.x[1] - 1.).abs() < 1e-13);
}
