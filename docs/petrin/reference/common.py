"""Evaluate at the same stock estimate and W for numerical diagnostics only."""

import sys
from pathlib import Path

import numpy as np
import petrin_upstream as ref

root = Path(__file__).resolve().parents[1]
name = sys.argv[1]
d = np.load(root / "results/stock2.npz")
b = ref.pyblp
b.options.verbose = False
# Match the absolute central half-step used in the Rust robustness check.
b.options.finite_differences_epsilon = 2e-4
p, m, _, _ = ref.build()
print("version", b.__version__, b.__file__, flush=True)
r = p.solve(
    sigma=d["sigma"],
    pi=d["pi"],
    W=d["W"],
    delta=d["delta"],
    method="1s",
    initial_update=False,
    optimization=b.Optimization("return"),
    iteration=b.Iteration("squarem", {"atol": 1e-13}),
    W_type="clustered",
    se_type="clustered",
    micro_moments=m,
    check_optimality="both",
)
assert np.array_equal(r.theta, d["theta"])
assert np.array_equal(r.W, d["W"])
jac = r.compute_demand_jacobians("prices")
sizes = np.unique(p.products.market_ids, return_counts=True)[1]
assert sizes.sum() == len(jac)
price = np.concatenate(
    [x[:, :n].ravel() for x, n in zip(np.split(jac, np.cumsum(sizes)[:-1]), sizes)]
)
data = {
    k: getattr(r, k)
    for k in (
        "theta",
        "objective",
        "W",
        "gradient",
        "hessian",
        "xi_by_theta_jacobian",
        "omega_by_theta_jacobian",
        "micro_by_theta_jacobian",
        "parameter_covariances",
        "tilde_costs",
        "delta",
        "moments",
        "beta",
        "gamma",
        "micro",
        "moments_jacobian",
    )
}
data["price"] = price
data["costs"] = r.compute_costs()
assert all(np.isfinite(x).all() for x in data.values())
np.savez(root / f"results/common_{name}.npz", **data)
print(
    "objective",
    r.objective,
    "price entries",
    len(price),
    "smallest Hessian eigenvalue",
    np.linalg.eigvalsh(r.hessian)[0],
    flush=True,
)
