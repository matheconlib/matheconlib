import pathlib
import sys
import time

import numpy as np
import petrin_upstream as ref

ref.pyblp.options.verbose = False
root = pathlib.Path(__file__).resolve().parents[1]
problem, micro, sigma, pi = ref.build()
if sys.argv[1] == "design":
    p = problem.products
    with open(root / "reference/design.txt", "w") as f:
        f.write(f"{problem.N} {problem.K1} {problem.K3} {problem.MD} {problem.MS}\n")
        for x in [p.X1, p.X3, p.ZD, p.ZS]:
            np.savetxt(f, x, fmt="%.17g")
        ids, mapped = np.unique(p.clustering_ids, return_inverse=True)
        np.savetxt(f, mapped.reshape(-1, 1), fmt="%d")
        np.savetxt(f, np.array([m.value for m in micro]).reshape(-1, 1), fmt="%.17g")
    print(
        "DESIGN_READY",
        problem.N,
        problem.K1,
        problem.K3,
        problem.MD,
        problem.MS,
        len(ids),
        flush=True,
    )
    sys.exit()
label = sys.argv[1]
ref.pyblp.options.verbose = True
print("PACKAGE", ref.pyblp.__version__, ref.pyblp.__file__, flush=True)
start = time.perf_counter()
r = ref.solve(problem, micro, sigma, pi, "estimate")
elapsed = time.perf_counter() - start
print("SOLVE_ONLY_SECONDS", repr(elapsed), flush=True)
fields = [
    "W",
    "updated_W",
    "moments",
    "moments_covariances",
    "parameters",
    "parameters_se",
    "parameter_covariances",
    "theta",
    "gamma",
    "beta",
    "delta",
    "tilde_costs",
    "xi",
    "omega",
    "micro",
    "objective",
    "gradient",
    "hessian",
    "xi_by_theta_jacobian",
    "omega_by_theta_jacobian",
    "micro_by_theta_jacobian",
    "sigma",
    "pi",
    "converged",
    "optimization_iterations",
    "objective_evaluations",
    "cumulative_optimization_iterations",
    "cumulative_objective_evaluations",
    "fp_converged",
    "fp_iterations",
    "contraction_evaluations",
    "cumulative_fp_iterations",
    "cumulative_contraction_evaluations",
    "optimization_time",
    "total_time",
    "step",
]
while r is not None:
    data = {k: getattr(r, k) for k in fields if hasattr(r, k)}
    for k, v in vars(r).items():
        if isinstance(v, (np.ndarray, int, float, bool, np.number)):
            data.setdefault(k, v)
    data["solve_elapsed"] = elapsed
    data["package_path"] = ref.pyblp.__file__
    data["package_version"] = ref.pyblp.__version__
    np.savez(root / f"results/{label}{r.step}.npz", **data)
    print(
        "SAVED",
        label,
        r.step,
        "objective",
        r.objective,
        "converged",
        r.converged,
        flush=True,
    )
    r = getattr(r, "last_results", None)
