#!/usr/bin/env python3
"""Reproducible demand-side two-step estimation. See MixedLogitGMM.md.

Compare PyBLP with compiled Lean and optionally Rust and Rattle on one panel.
Each worker inverts shares and returns derivatives. Python runs the optimizer and GMM
linear algebra. A separate interval check validates the exported inverses.
"""

import os

for name in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[name] = "1"

import argparse
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

import numpy as np
import pyblp
import scipy
from check_mixed_logit_inverse import certify
from scipy.optimize import minimize
from scipy.special import softmax

pyblp.options.verbose = False
TOL = 2e-13
BOUNDS = [(0.0, 2.5)]
OPTIONS = dict(ftol=1e-10, gtol=1e-5, maxls=50)
ITERATION = pyblp.Iteration("squarem", {"atol": TOL})


def shares(delta, x, sigma):
    indices = delta.reshape(x.shape) + np.array([-1.0, 1.0])[:, None, None] * sigma * x
    return softmax(np.pad(indices, ((0, 0), (0, 0), (1, 0))), axis=2).mean(axis=0)


def panel(seed, markets=180, products=6, *, sigma=1.05):
    rng = np.random.default_rng(seed)
    n = markets * products
    x, cost, shock = rng.uniform(-1, 1, (3, n))
    # Cost shifts prices. The unobserved product quality also enters prices.
    price = 2 + 0.4 * x + 0.65 * cost + 0.25 * shock
    X = np.column_stack((np.ones(n), x, price))
    Z = np.column_stack((np.ones(n), x, cost, x**2, x * cost, cost**2, x**3, x**2 * cost))
    delta = X @ np.array([0.4, 0.85, -1.1]) + 0.25 * shock
    x = x.reshape(markets, products)
    return X, Z, x, shares(delta, x, sigma)


@contextmanager
def compiled_inverse(name, x, s, rattle_worker=None, *, rust_worker=None):
    """Start one compiled worker per panel. Include request I/O in each timing."""
    root = Path(__file__).resolve().parents[1]
    source = "MathEconLibExamples/Econometrics/MixedLogitInversion.lean"
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "inverse"
        if name == "Lean":
            c = exe.with_suffix(".c")
            subprocess.run(["lake", "env", "lean", "-c", c, source], cwd=root, check=True)
            flags = (
                ["-ffunction-sections", "-Wl,--gc-sections"] if platform.system() == "Linux" else []
            )
            subprocess.run(["leanc", "-O3", *flags, "-o", exe, c], cwd=root, check=True)
        elif name == "Rust" and rust_worker is not None:
            exe = rust_worker
        elif name == "Rust":
            subprocess.run(
                ["rustc", "--edition=2021", "-O", "docs/mixed_logit_inverse.rs", "-o", exe],
                cwd=root,
                check=True,
            )
        elif name == "Rattle" and rattle_worker is not None:
            exe = rattle_worker
        else:
            raise ValueError(f"Missing worker for {name}")
        with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            proc.stdin.write(struct.pack("<QQ", *x.shape))
            proc.stdin.write(x.astype("<f8").tobytes())
            proc.stdin.write(s.astype("<f8").tobytes())
            proc.stdin.flush()
            if proc.stdout.read(1) != b"\x01":
                raise RuntimeError(f"{name} did not load the panel")

            def invert(sigma):
                proc.stdin.write(struct.pack("<d", sigma))
                proc.stdin.flush()
                raw = proc.stdout.read(16 * x.size)
                if len(raw) != 16 * x.size:
                    raise RuntimeError(f"{name} inversion failed")
                return np.frombuffer(raw, dtype="<f8").reshape(2, x.size)

            try:
                yield invert
            finally:
                if proc.poll() is None:
                    proc.stdin.write(struct.pack("<d", -1.0))
                    proc.stdin.flush()
            if proc.wait() != 0:
                raise RuntimeError(f"{name} worker exited with an error")


def fit(data, invert):
    X, Z, x, _ = data
    n = len(X)
    A = Z.T @ X / n
    W = np.linalg.inv(Z.T @ Z / n)
    start = np.array([0.75])
    stages = []
    for _ in range(2):
        H = np.linalg.solve(A.T @ W @ A, A.T @ W)

        def evaluate(t):
            d, dd = invert(t[0])
            b = H @ (Z.T @ d / n)
            scores = Z * (d - X @ b)[:, None]
            g, dg = scores.mean(axis=0), Z.T @ dd / n
            return n * g @ W @ g, np.array([2 * n * dg @ W @ g]), b, dg, scores, d

        result = minimize(
            lambda t: evaluate(t)[:2],
            start,
            jac=True,
            method="L-BFGS-B",
            bounds=BOUNDS,
            options=OPTIONS,
        )
        if not result.success:
            raise ArithmeticError(result.message)
        if not 0 < result.x[0] < 2.5:
            raise ArithmeticError("boundary solution outside the interior SE example")
        start = result.x
        value, _, b, dg, scores, d = evaluate(start)
        clusters = scores.reshape(*x.shape, -1).sum(axis=1)
        clusters -= clusters.mean(axis=0)
        S = clusters.T @ clusters / n
        D = np.column_stack((dg, -A))
        B = np.linalg.solve(D.T @ W @ D, D.T @ W)
        se = np.sqrt(np.diag(B @ S @ B.T / n))
        stages.append((np.r_[start, b], se, value, d, scores.mean(axis=0), W))
        W = np.linalg.inv(S)
    return stages


def reference(data):
    X, Z, x, s = data
    ids = np.repeat(np.arange(len(x)), x.shape[1])
    products = dict(
        market_ids=ids,
        clustering_ids=ids,
        shares=s[:, 1:].ravel(),
        x=x.ravel(),
        prices=X[:, 2],
        demand_instruments=Z,
    )
    agents = dict(
        market_ids=np.repeat(np.arange(len(x)), 2),
        nodes=np.tile([-1.0, 1.0], len(x))[:, None],
        weights=np.full(2 * len(x), 0.5),
    )
    problem = pyblp.Problem(
        (pyblp.Formulation("1 + x + prices"), pyblp.Formulation("0 + x")),
        products,
        agent_data=agents,
        add_exogenous=False,
    )
    np.testing.assert_array_equal(problem.products.X1, X)
    np.testing.assert_array_equal(problem.products.ZD, Z)
    np.testing.assert_array_equal(problem.products.X2.ravel(), x.ravel())
    np.testing.assert_array_equal(problem.agents.nodes, agents["nodes"])
    np.testing.assert_array_equal(problem.agents.weights.ravel(), agents["weights"])
    initial = np.log(s[:, 1:] / s[:, :1]).reshape(-1, 1)
    stub = problem.solve(
        sigma=[[1.0]],
        delta=initial,
        method="1s",
        initial_update=False,
        optimization=pyblp.Optimization("return"),
        iteration=pyblp.Iteration("return"),
        check_optimality="gradient",
        error_behavior="raise",
    )
    np.testing.assert_array_equal(stub.delta, initial)
    opt = pyblp.Optimization("l-bfgs-b", OPTIONS)

    def solve():
        r = problem.solve(
            sigma=[[0.75]],
            sigma_bounds=([[0.0]], [[2.5]]),
            method="2s",
            initial_update=False,
            W_type="clustered",
            se_type="clustered",
            center_moments=True,
            scale_objective=True,
            iteration=ITERATION,
            optimization=opt,
            delta_behavior="first",
            check_optimality="gradient",
            error_behavior="raise",
        )
        stages = []
        for a in (r.last_results, r):
            if not a.converged or not a.fp_converged.all() or a.clipped_shares.any():
                raise ArithmeticError("PyBLP failed or clipped shares")
            stages.append(
                (
                    np.r_[a.sigma.ravel(), a.beta.ravel()],
                    np.r_[a.sigma_se.ravel(), a.beta_se.ravel()],
                    float(np.asarray(a.objective).item()),
                    a.delta.ravel(),
                    a.moments.ravel(),
                    a.W,
                )
            )
        return stages

    def inverse():
        return stub.compute_delta(iteration=ITERATION).ravel()

    return inverse, solve


def timed(fn, repeats):
    fn()  # one untimed warm-up
    times = []
    for _ in range(repeats):
        t = time.perf_counter_ns()
        value = fn()
        times.append((time.perf_counter_ns() - t) / 1e6)
    return value, statistics.median(times)


def check(left, right, atol):
    if not np.all(np.isfinite(left)) or not np.all(np.isfinite(right)):
        raise ArithmeticError("nonfinite output")
    np.testing.assert_allclose(left, right, rtol=0.0, atol=atol)
    return np.max(np.abs(np.asarray(left) - right))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=601)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument(
        "--rust", action="store_true", help="also compile the Rust worker with rustc"
    )
    parser.add_argument(
        "--rattle-worker",
        type=Path,
        metavar="EXE",
        help="also run rustc and this prebuilt Rattle executable (see MixedLogitGMM.md)",
    )
    args = parser.parse_args()
    workers = ["Lean"]
    if args.rust or args.rattle_worker:
        subprocess.run(["rustc", "--version"], check=True)
        workers.append("Rust")
    if args.rattle_worker:
        args.rattle_worker = args.rattle_worker.resolve(strict=True)
        print("Rattle executable supplied by caller. Its provenance is not checked by the driver.")
        workers.append("Rattle")
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    data = panel(args.seed)
    _, _, x, s = data
    slow_inv, slow_fit = reference(data)
    subprocess.run(["lean", "--version"], cwd=Path(__file__).resolve().parents[1], check=True)
    print(
        platform.machine(),
        "NumPy",
        np.__version__,
        "SciPy",
        scipy.__version__,
        "PyBLP",
        pyblp.__version__,
        "seed",
        args.seed,
        "repeats",
        args.repeats,
    )
    runs = {}
    for name in workers:
        with compiled_inverse(name, x, s, args.rattle_worker) as invert:
            delta, ti = timed(lambda: invert(1.0)[0], args.repeats)
            stages, tf = timed(lambda: fit(data, invert), args.repeats)
            # Check each analytic derivative at fixed shares away from the boundary.
            h = 1.0e-5
            check(invert(1.0)[1], (invert(1.0 + h)[0] - invert(1.0 - h)[0]) / (2 * h), 1e-7)
        runs[name] = (delta, stages, ti, tf)
    ref_delta, ri = timed(slow_inv, args.repeats)
    ref, rf = timed(slow_fit, args.repeats)
    for name, (fixed, stages, _, _) in runs.items():
        print(name, "fixed-sigma utility gap", check(fixed, ref_delta, 1e-9))
        for i, (a, b) in enumerate(zip(stages, ref, strict=True), 1):
            diffs = [
                check(u, v, tol)
                for u, v, tol in zip(a, b, [1e-5, 1e-5, 1e-6, 1e-5, 1e-7, 1e-5], strict=True)
            ]
            print(name, "stage", i, "sigma, constant, x, price", a[0], "SE", a[1], "N*g'Wg", a[2])
            print(
                name,
                "max abs gaps (coefficients, SE, objective, utilities, moments, weights)",
                *diffs,
            )
    runs["PyBLP"] = (ref_delta, ref, ri, rf)
    # Match shares and bound the utility errors separately from the estimator timings.
    for name, (fixed, stages, ti, tf) in runs.items():
        check(shares(fixed, x, 1.0), s, 1e-10)
        for coef, _, _, d, _, _ in stages:
            check(shares(d, x, coef[0]), s, 1e-10)
        start = time.perf_counter()
        bounds = [certify(x, s, 1.0, fixed)]
        bounds.extend(certify(x, s, step[0][0], step[3]) for step in stages)
        verification = time.perf_counter() - start
        print(name, "utility error bounds (fixed, first, second)", *bounds)
        print(
            f"{name} median inversion ms {ti:.4f} | two-step GMM ms {tf:.4f} | checks s {verification:.4f}"
        )


if __name__ == "__main__":
    main()
