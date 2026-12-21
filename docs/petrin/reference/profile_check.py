"""Explain the local gap at the seven points by exchanging the profiled moments.

Runs after seven.sh. Uses the pinned Unified.6 scalar optimizer callback as an
independent source of moments and linear IV coefficients. No inputs flow from
this diagnostic to either fit. The cost and demand Jacobians used to transport
the discrepancies are computed by the Rust forward path.
"""

import csv
import os
import sys
from pathlib import Path

import numpy as np

repo = Path(os.environ["UNIFIED6_REPO"]).resolve()
os.environ["PYBLP_PATH"] = str(repo)
sys.path.insert(0, str(repo / "benchmarks"))
import petrin
import petrin_gradient


class Trace(petrin.pyblp.Problem):
    def _compute_progress(self, *args, **kwargs):
        result = super()._compute_progress(*args, **kwargs)
        if kwargs.get("scalar_only"):
            assert result.used_petrin_adjoint and not result.errors
            self.traces.append(result)
        return result


petrin.pyblp.options.verbose = False
assert petrin.pyblp.__version__ == "1.3.0+unified.6"
problem, moments, sigma, pi = petrin.build(Trace)
problem.traces = []
with np.load(
    repo / "benchmarks/petrin-959/work-gradient.npz", allow_pickle=False
) as source:
    W, points = source["W"], source["points"]
    archived = source["adjoint_g"]
values = petrin_gradient.measure(problem, sigma, pi, moments, True, W, points, 1)
rust = np.loadtxt(".local/seven-raw.csv", delimiter=",")
assert len(problem.traces) == len(points) == len(rust) == len(values) == 7
rows = []


def norm(x):
    return float(np.max(np.abs(x)))


for i, (p, r) in enumerate(zip(problem.traces, rust)):
    np.testing.assert_array_equal(p.theta.ravel(), points[i])
    np.testing.assert_array_equal(p.W, W)
    g_r, g_u = r[4844:4917], p.mean_g.ravel()
    jac = r[4917:-25].reshape(73, 38)
    b_r, b_u = r[-25:], np.r_[p.beta.ravel(), p.gamma.ravel()]
    assert len(b_u) == 25
    # J = [G, -A]. The difference in g induced by b alone is -A(b_R - b_U).
    linear = jac[:, 13:] @ (b_r - b_u)
    scale = (2 * problem.N) * (jac[:, :13].T @ W)
    grad_r, grad_u = r[3:16], p.gradient.ravel()
    np.testing.assert_allclose(scale @ g_r, grad_r, atol=1e-7, rtol=1e-9)
    # Same moment vector and W. Apply the original within-method tolerance
    # to the derivative calculation once the profile residuals agree.
    np.testing.assert_allclose(scale @ g_u, grad_u, atol=2e-7, rtol=1e-9)
    rows.append(
        {
            "point": i,
            "unified6_seconds": values[i][-1][0],
            "rust_seconds": r[1],
            "local_gradient_gap": norm(grad_r - grad_u),
            "gap_at_common_moments": norm(scale @ g_u - grad_u),
            "gap_after_linear_adjustment": norm((grad_r - grad_u) - scale @ linear),
            "linear_coefficient_gap": norm(b_r - b_u),
            "unified_local_vs_archive": norm(grad_u - archived[i]),
            "rust_vs_archive": norm(grad_r - archived[i]),
        }
    )

with open("results/profile_check.csv", "w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
for k in rows[0]:
    if k != "point":
        print(k, max(r[k] for r in rows))
