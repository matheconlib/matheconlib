"""PyBLP side of the matched graph fit. No Lean-BLP calls in this process."""

import json
import sys
from pathlib import Path
from time import perf_counter

import numpy as np
import pyblp as py
from reference import X0, Sample, cols, ii, jj, make_problem, mask, root
from scipy.optimize import minimize


def run(agent_file, out):
    out.mkdir(exist_ok=True, parents=True)
    sample = Sample(make_problem(agent_file))
    start = np.zeros(16)
    start[mask("attributes")] = json.loads((root / "examples/pilot.json").read_text())
    start[start == 0] = 0.01
    sign = np.r_[np.ones(15), -1.0]
    scale = np.r_[np.ones(15), 10.0]
    low = np.r_[np.where(ii == jj, 0.0, -np.inf), 0.001]
    pilot = X0.copy()
    sigma = np.zeros((6, 6))
    sigma[cols[ii], cols[jj]] = pilot[:-1]
    pi = np.zeros((6, 1))
    pi[1, 0] = -pilot[-1]
    upper = np.full_like(pi, np.inf)
    upper[1, 0] = -0.001
    pr = sample.pr
    stages = []
    trace = []
    np.savez(
        out / "design.npz",
        xd=sample.xd,
        xs=sample.xs,
        zd=sample.zd,
        zs=sample.zs,
        pilot=pilot,
        start=start,
        weights=pr.agents.weights.ravel(),
        nodes=pr.agents.nodes,
        inv_income=pr.agents.demographics.ravel(),
        market_ids=pr.agents.market_ids.ravel().astype(int),
    )

    def solve(initial, bounds, objective_function, iteration_callback, **kw):
        stage = len(stages) + 1
        t0 = start.copy() if stage == 1 else initial.ravel() * sign
        elapsed = perf_counter()
        clips = []

        def fun(z):
            t = z * scale
            val, grad, progress = objective_function(t * sign)
            if not np.all(progress.fp_converged):
                raise ArithmeticError("failed PyBLP inversion")
            clips.append(int(progress.clipped_costs.sum()))
            iteration_callback()
            trace.append([stage, len(clips), val, *t])
            if len(clips) == 1 or len(clips) % 20 == 0:
                print(
                    stage,
                    len(clips),
                    float(val),
                    clips[-1],
                    perf_counter() - elapsed,
                    flush=True,
                )
            return val / 100, grad.ravel() * sign * scale / 100

        res = minimize(
            fun,
            t0 / scale,
            jac=True,
            method="L-BFGS-B",
            bounds=list(zip(low / scale, np.full(16, np.inf), strict=True)),
            options={
                "maxcor": 25,
                "maxls": 45,
                "maxiter": 300,
                "ftol": 1e-14,
                "gtol": 1e-9,
            },
        )
        stages.append(
            {
                "seconds": perf_counter() - elapsed,
                "evaluations": res.nfev,
                "iterations": res.nit,
                "initial": t0.tolist(),
                "max_clips": max(clips),
                "trials_clipped": sum(n > 0 for n in clips),
                "success": bool(res.success),
                "message": str(res.message),
            }
        )
        print(stage, stages[-1], flush=True)
        return res.x * scale * sign, res.success

    initial_delta = np.empty(sample.n)
    for y in np.unique(sample.prod["market_ids"]):
        ix = sample.prod["market_ids"] == y
        s = sample.prod["shares"][ix]
        initial_delta[ix] = np.log(s / (1 - s.sum()))
    np.save(out / "initial_delta.npy", initial_delta)
    t = perf_counter()
    fit = pr.solve(
        sigma,
        pi,
        pi_bounds=(np.full_like(pi, -np.inf), upper),
        costs_bounds=(0.001, None),
        initial_update=True,
        method="2s",
        W_type="clustered",
        se_type="clustered",
        center_moments=True,
        optimization=py.Optimization(solve),
        iteration=py.Iteration(
            "squarem", {"atol": 1e-12, "rtol": 0, "max_evaluations": 5000}
        ),
        delta=initial_delta,
        delta_behavior="last",
        error_behavior="raise",
        check_optimality="gradient",
    )
    total = perf_counter() - t
    for k, f in enumerate([fit.last_results.last_results, fit.last_results, fit]):
        np.savez(
            out / f"step{k}.npz",
            theta=f.theta.ravel() * sign,
            delta=f.delta.ravel(),
            costs=np.exp(f.tilde_costs.ravel()),
            W=f.W,
            updated_W=f.updated_W,
            xi=f.xi.ravel(),
            omega=f.omega.ravel(),
            beta=f.beta.ravel(),
            gamma=f.gamma.ravel(),
            gradient=f.gradient.ravel() * sign,
            objective=float(np.asarray(f.objective).item()),
            clipped=int(f.clipped_costs.sum()),
            se=np.sqrt(np.diag(f.parameter_covariances) / sample.n),
        )
        print(k, f.objective, f.theta.ravel() * sign, flush=True)
    np.savetxt(out / "trace.csv", trace, delimiter=",")
    (out / "timing.json").write_text(
        json.dumps(
            {"pyblp": py.__version__, "seconds": total, "stages": stages}, indent=2
        )
        + "\n"
    )
    assert fit.converged and len(stages) == 2 and all(z["success"] for z in stages)
    print("PyBLP seconds", total, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))
