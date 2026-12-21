//! Independent forward tangents at a fixed finite-draw demand/supply endpoint.
//! No clipping is applied: the second result differentiates raw marginal costs.

use super::Market;

#[link(name = "Accelerate", kind = "framework")]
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

// A is symmetric; RHS and solution are column-major, one column per parameter.
fn solve(mut a: Vec<f64>, b: &mut [f64], n: usize) {
    assert_eq!(a.len(), n * n);
    assert_eq!(b.len(), n * 16);
    let dim = i32::try_from(n).unwrap();
    let mut info = 0;
    unsafe {
        dposv_(
            b"L".as_ptr(),
            &dim,
            &16,
            a.as_mut_ptr(),
            &dim,
            b.as_mut_ptr(),
            &dim,
            &mut info,
        );
    }
    assert_eq!(info, 0, "forward tangent Cholesky failed");
    assert!(b.iter().all(|v| v.is_finite()));
}

fn offset_derivative(m: &Market, i: usize, j: usize, k: usize) -> f64 {
    if k == 15 {
        return -m.products[j].p / m.agents[i].y;
    }
    let mut col = 0;
    for r in 0..5 {
        for c in 0..=r {
            if col == k {
                return m.products[j].x[r] * m.agents[i].v[c];
            }
            col += 1;
        }
    }
    unreachable!()
}

/// Return (d delta / d theta, d raw_cost / d theta), product-major n by 16.
/// The supplied delta and costs must solve demand and ownership pricing at theta.
/// Groups must partition all products. Draw weights retain their original mass.
pub fn derivatives(
    m: &Market,
    groups: &[Vec<usize>],
    theta: &[f64; 16],
    delta: &[f64],
    costs: &[f64],
) -> (Vec<f64>, Vec<f64>) {
    let n = m.products.len();
    assert!(n > 0 && !m.agents.is_empty());
    assert_eq!(delta.len(), n);
    assert_eq!(costs.len(), n);
    assert!(theta
        .iter()
        .chain(delta)
        .chain(costs)
        .all(|x| x.is_finite()));
    assert!(theta[15] > 0.);
    let mut seen = vec![false; n];
    for g in groups {
        assert!(!g.is_empty());
        for &j in g {
            assert!(j < n && !seen[j], "groups must partition products");
            seen[j] = true;
        }
    }
    assert!(seen.iter().all(|x| *x));
    let mut q = vec![0.; m.agents.len() * n];
    let mut jac = vec![0.; n * n];
    let mut dd = vec![0.; n * 16];
    for (i, agent) in m.agents.iter().enumerate() {
        assert!(agent.y.is_finite() && agent.y > 0.);
        assert!(agent.w.is_finite() && agent.w >= 0.);
        let row = &mut q[i * n..(i + 1) * n];
        let mut shift: f64 = 0.;
        for j in 0..n {
            row[j] = delta[j]
                + (0..16)
                    .map(|k| theta[k] * offset_derivative(m, i, j, k))
                    .sum::<f64>();
            assert!(row[j].is_finite());
            shift = shift.max(row[j]);
        }
        let mut den = (-shift).exp();
        for v in row.iter_mut() {
            *v = (*v - shift).exp();
            den += *v;
        }
        for v in row.iter_mut() {
            *v /= den;
        }
        for j in 0..n {
            jac[j * n + j] += agent.w * row[j];
            for l in 0..n {
                jac[j * n + l] -= agent.w * row[j] * row[l];
            }
        }
        for k in 0..16 {
            let avg = (0..n)
                .map(|j| row[j] * offset_derivative(m, i, j, k))
                .sum::<f64>();
            for j in 0..n {
                dd[k * n + j] -= agent.w * row[j] * (offset_derivative(m, i, j, k) - avg);
            }
        }
    }
    // J_delta delta_k = -partial_k shares, with observed shares held fixed.
    solve(jac, &mut dd, n);
    let mut dq = vec![0.; q.len() * 16];
    for i in 0..m.agents.len() {
        for k in 0..16 {
            let avg = (0..n)
                .map(|j| q[i * n + j] * (dd[k * n + j] + offset_derivative(m, i, j, k)))
                .sum::<f64>();
            for j in 0..n {
                dq[(i * n + j) * 16 + k] =
                    q[i * n + j] * (dd[k * n + j] + offset_derivative(m, i, j, k) - avg);
            }
        }
    }
    let mut dc = vec![0.; n * 16];
    for group in groups {
        let f = group.len();
        let margin: Vec<_> = group.iter().map(|&j| m.products[j].p - costs[j]).collect();
        let mut matrix = vec![0.; f * f];
        let mut rhs = vec![0.; f * 16];
        for (i, agent) in m.agents.iter().enumerate() {
            let slope = theta[15] / agent.y;
            let qm = group
                .iter()
                .enumerate()
                .map(|(h, &j)| q[i * n + j] * margin[h])
                .sum::<f64>();
            for (h, &j) in group.iter().enumerate() {
                let qj = q[i * n + j];
                matrix[h * f + h] += agent.w * slope * qj;
                for (l, &v) in group.iter().enumerate() {
                    matrix[h * f + l] -= agent.w * slope * qj * q[i * n + v];
                }
            }
            for k in 0..16 {
                let dqm = group
                    .iter()
                    .enumerate()
                    .map(|(h, &j)| dq[(i * n + j) * 16 + k] * margin[h])
                    .sum::<f64>();
                let dslope = if k == 15 { 1. / agent.y } else { 0. };
                for (h, &j) in group.iter().enumerate() {
                    let qj = q[i * n + j];
                    let dqj = dq[(i * n + j) * 16 + k];
                    rhs[k * f + h] += agent.w
                        * (dslope * qj * (margin[h] - qm)
                            + slope * (dqj * (margin[h] - qm) - qj * dqm));
                }
            }
        }
        // M margin = observed shares implies M cost_k = M_k margin.
        solve(matrix, &mut rhs, f);
        for (h, &j) in group.iter().enumerate() {
            for k in 0..16 {
                dc[j * 16 + k] = rhs[k * f + h];
            }
        }
    }
    let mut product_dd = vec![0.; n * 16];
    for j in 0..n {
        for k in 0..16 {
            product_dd[j * 16 + k] = dd[k * n + j];
        }
    }
    (product_dd, dc)
}
