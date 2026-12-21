//! Inverse BFGS with a strong Wolfe search and safeguarded interpolation.
use crate::dense::{dot, norm};
type Point<const K: usize> = [f64; K];
pub struct Opt<const K: usize> {
    pub point: Point<K>,
    pub it: usize,
    pub calls: usize,
    pub invalid: usize,
}
#[derive(Copy, Clone)]
struct Trial {
    a: f64,
    f: f64,
    slope: f64,
}
impl Trial {
    // Stationary point of the cubic Hermite interpolant on the search line.
    fn cubic(self, r: Self) -> f64 {
        let h = r.a - self.a;
        let d = self.slope + r.slope - 3. * (r.f - self.f) / h;
        let root = (d * d - self.slope * r.slope).max(0.).sqrt().copysign(h);
        self.a + h * (root - self.slope + d) / (2. * root + r.slope - self.slope)
    }
}
pub fn minimize<const K: usize>(
    mut x: Point<K>,
    mut eval: impl FnMut(&Point<K>) -> Result<(f64, Point<K>), String>,
) -> Result<Opt<K>, String> {
    let mut h = [[0.; K]; K];
    for (i, row) in h.iter_mut().enumerate() {
        row[i] = 1.;
    }
    let (mut f, mut g) = eval(&x)?;
    let mut calls = 1;
    let mut invalid = 0;
    let mut improvement = 0.5 * dot(&g, &g).sqrt();
    for it in 0..200 * K {
        eprintln!(
            "iteration={it} calls={calls} objective={f:.12} gradient={:.6e}",
            norm(&g)
        );
        if norm(&g) <= 1e-4 {
            return Ok(Opt {
                point: x,
                it,
                calls,
                invalid,
            });
        }
        let dir: Point<K> = std::array::from_fn(|j| -dot(&h[j], &g));
        let deriv = dot(&dir, &g);
        if !(deriv < 0.) {
            return Err("BFGS lost descent".into());
        }
        let mut a = (-2.02 * improvement / deriv).min(1.);
        if a <= 0. {
            a = 1.;
        }
        let mut best = Trial {
            a: 0.,
            f,
            slope: deriv,
        };
        let mut other: Option<Trial> = None;
        let mut accepted = None;
        let mut cap = 5. * a;
        for _ in 0..60 {
            let y = std::array::from_fn(|j| x[j] + a * dir[j]);
            calls += 1;
            let (v, dy) = match eval(&y) {
                Ok(t) => t,
                Err(err) => {
                    invalid += 1;
                    eprintln!("reject trial {a} ({err})");
                    a = (a + best.a) / 2.;
                    continue;
                }
            };
            let slope = dot(&dir, &dy);
            let trial = Trial { a, f: v, slope };
            if v <= f + 1e-4 * a * deriv && slope.abs() <= -0.9 * deriv {
                accepted = Some((y, v, dy));
                break;
            }
            let gap = a - best.a;
            let cubic = best.cubic(trial);
            let secant = a - gap * slope / (slope - best.slope);
            let mut next;
            if v > best.f || v > f + 1e-4 * a * deriv {
                let q = best.a + 0.5 * gap * best.slope / (best.slope - (v - best.f) / gap);
                next = if (cubic - best.a).abs() <= (q - best.a).abs() {
                    cubic
                } else {
                    (q + cubic) / 2.
                };
                other = Some(trial);
            } else {
                if slope * best.slope < 0. {
                    next = if (cubic - a).abs() > (secant - a).abs() {
                        cubic
                    } else {
                        secant
                    };
                    other = Some(best);
                } else if let Some(b) = other {
                    next = if (cubic - a).abs() < (secant - a).abs() {
                        cubic
                    } else {
                        secant
                    };
                    if (next - a).abs() > 0.66 * (b.a - a).abs() {
                        next = a + 0.66 * (b.a - a);
                    }
                } else {
                    next = if slope.abs() < best.slope.abs() && cubic > a {
                        cubic.max(secant).min(cap)
                    } else {
                        cap
                    };
                }
                best = trial;
            }
            if let Some(b) = other {
                if !(next > best.a.min(b.a) && next < best.a.max(b.a)) {
                    next = (best.a + b.a) / 2.;
                }
            } else {
                cap = next + 4. * (next - best.a);
            }
            a = next;
        }
        let (y, fy, gy) = accepted.ok_or_else(|| {
            format!(
                "strong Wolfe failed at {x:?} with objective {f} gradient {}",
                norm(&g)
            )
        })?;
        let s: Point<K> = std::array::from_fn(|i| y[i] - x[i]);
        let r: Point<K> = std::array::from_fn(|i| gy[i] - g[i]);
        let hr: Point<K> = std::array::from_fn(|i| dot(&h[i], &r));
        let rho = 1. / dot(&s, &r);
        let a = rho * (1. + rho * dot(&r, &hr));
        for i in 0..K {
            for j in 0..=i {
                h[i][j] += a * s[i] * s[j] - rho * (s[i] * hr[j] + s[j] * hr[i]);
                h[j][i] = h[i][j];
            }
        }
        improvement = f - fy;
        x = y;
        g = gy;
        f = fy;
    }
    Err("BFGS iteration limit".into())
}
#[test]
fn quadratic() {
    let z = minimize([2., -1.], |x| {
        Ok((x[0] * x[0] + 3. * x[1] * x[1], [2. * x[0], 6. * x[1]]))
    })
    .unwrap();
    assert!(norm(&z.point) < 1e-4);
}
