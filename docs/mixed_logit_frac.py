#!/usr/bin/env python3
"""FRAC, piecewise polynomial GMM and full demand refinement. See MixedLogitFRAC.md."""

import argparse
import subprocess
import tempfile
from pathlib import Path

import mixed_logit_gmm as blp
import numpy as np

MAX = blp.BOUNDS[0][1]


def expansion(x, s, *, fourth=True):
    """Columns of inverse utility in v = sigma squared, through order v squared."""
    w = s[:, 1:]
    m = (w * x).sum(axis=1, keepdims=True)
    odds = np.log(w / s[:, :1])
    L = x * (m - 0.5 * x)
    if not fourth:
        return np.column_stack((odds.ravel(), L.ravel()))
    z = x - m
    m3 = (w * z * z * z).sum(axis=1, keepdims=True) - s[:, :1] * m * m * m
    H = ((z * z) ** 2 - (m * m) ** 2) / 12 - x * m3 / 3
    return np.column_stack((odds.ravel(), L.ravel(), H.ravel()))


def minimize_cell(R, W, upper):
    """Compare endpoints and real stationary points in floating point."""
    G = R.T @ W @ R
    G = (G + G.T) / 2
    candidates = [0.0, upper]
    if R.shape[1] == 2:
        if G[1, 1] > 0:
            candidates.append(np.clip(-G[0, 1] / G[1, 1], 0, upper))
    else:
        c = [4 * G[2, 2], 6 * G[1, 2], 2 * (G[1, 1] + 2 * G[0, 2]), 2 * G[0, 1]]
        for root in np.roots(c):
            if abs(root.imag) <= 1e-7 * (1 + abs(root.real)) and 0 < root.real < upper:
                candidates.append(root.real)
    u = np.array(candidates)
    g = R[:, :1] + R[:, 1:2] * u
    if R.shape[1] == 3:
        g += R[:, 2:] * (u * u)
    values = (g * (W @ g)).sum(axis=0)
    i = np.argmin(values)
    return values[i], u[i]


def cells(T, inverse, count):
    """Cache moment nodes once per panel. Both GMM weights use the same nodes."""
    if count < 1:
        raise ValueError("use at least one cell")
    grid = np.linspace(0, MAX, 2 * count + 1)
    y = np.stack([T @ inverse(t)[0] for t in grid])
    a, m, b = y[:-1:2], y[1::2], y[2::2]
    return np.stack((a, 4 * m - 3 * a - b, 2 * (b - 2 * m + a)), axis=2)


def polish(t, T, P, W, inverse, basis):
    """Refine the full profile in variance coordinates. The derivative at zero is L."""
    previous = None
    v = t * t
    for _ in range(16):
        t = np.sqrt(v)
        if v == 0:
            d, dv = basis[:, 0], basis[:, 1]
            dd = np.zeros_like(d)
        else:
            d, dd = inverse(t)
            dv = dd / (2 * t)
        g, dg = P @ (T @ d), P @ (T @ dv)
        score = dg @ W @ g
        if (v == 0 and score >= 0) or (v == MAX**2 and score <= 0):
            return t, d, dd
        curvature = dg @ W @ dg
        if previous is not None:
            v0, score0 = previous
            curvature = (score - score0) / (v - v0)
        if curvature <= 0:
            break
        if abs(2 * len(d) * score) < 1e-8:
            return t, d, dd
        previous = v, score
        v = np.clip(v - score / curvature, 0.0, MAX**2)
        if v == previous[0]:
            break
    raise ArithmeticError("refinement failed, use a finer grid or the bounded reference fit")


def fit(data, mode, inverse=None, count=0):
    X, Z, x, s = data
    n = len(X)
    T = Z.T / n
    A = T @ X
    W = np.linalg.inv(T @ Z)
    if mode == "grid":
        nodes = cells(T, inverse, count)
    elif mode in ("second", "fourth", "refine"):
        basis = expansion(x, s, fourth=mode != "second")
        Y = T @ basis
    else:
        raise ValueError(mode)
    stages = []
    for stage in range(2):
        H = np.linalg.solve(A.T @ W @ A, A.T @ W)
        P = np.eye(len(W)) - A @ H
        if mode == "grid":
            _, k, u = min(
                (loss, k, u)
                for k, R in enumerate(P @ nodes)
                for loss, u in [minimize_cell(R, W, 1.0)]
            )
            sigma = MAX * (k + u) / count
            # Refresh utilities, derivatives and reported quantities at the chosen point.
            d, dd = inverse(sigma)
        elif mode == "refine":
            initial = stages[0][0][0] if stage else np.sqrt(minimize_cell(P @ Y, W, MAX**2)[1])
            sigma, d, dd = polish(initial, T, P, W, inverse, basis)
        else:
            _, v = minimize_cell(P @ Y, W, MAX**2)
            sigma = np.sqrt(v)
            d = basis[:, 0] + v * basis[:, 1]
            dd = 2 * sigma * basis[:, 1]
            if mode == "fourth":
                d += v * v * basis[:, 2]
                dd += 4 * sigma * v * basis[:, 2]
        b = H @ (T @ d)
        scores = Z * (d - X @ b)[:, None]
        g = scores.mean(axis=0)
        clusters = scores.reshape(*x.shape, -1).sum(axis=1)
        clusters -= clusters.mean(axis=0)
        S = clusters.T @ clusters / n
        se = None
        if 0 < sigma < MAX:
            D = np.column_stack((T @ dd, -A))
            B = np.linalg.solve(D.T @ W @ D, D.T @ W)
            se = np.sqrt(np.diag(B @ S @ B.T / n))
        stages.append((np.r_[sigma, b], se, n * g @ W @ g, d, g, W))
        if not stage:
            W = np.linalg.inv(S)
    return stages


def relaxed(data):
    """Unrestricted first-stage feature coefficients with the same weight."""
    X, Z, x, s = data
    T = Z.T / len(X)
    A, Y = T @ X, T @ expansion(x, s)
    W = np.linalg.inv(T @ Z)
    R = Y - A @ np.linalg.solve(A.T @ W @ A, A.T @ W @ Y)
    G = R.T @ W @ R
    return np.linalg.solve(G[1:, 1:], -G[1:, 0])


def check_cells():
    blp.check(expansion(np.ones((1, 1)), np.array([[0.75, 0.25]]))[0, 1:], [-0.25, -1 / 192], 1e-15)
    for r, loss in [([1, 0, 0], 1), ([-3, 1, 0], 4), ([1, 1, 1], 1), ([0.16, -1, 1], 0)]:
        blp.check(minimize_cell(np.array([r]), np.eye(1), 1.0)[0], loss, 1e-12)
    rng = np.random.default_rng(916)
    u = np.linspace(0, 1, 1001)
    for R in rng.normal(size=(64, 5, 3)):
        value, t = minimize_cell(R, np.eye(5), 1.0)
        grid = np.sum((R @ np.stack((np.ones_like(u), u, u * u))) ** 2, axis=0)
        if not 0 <= t <= 1 or value > grid.min() + 1e-11:
            raise AssertionError("cell lost to the grid")


def stress():
    """Compare against a global surrogate on additional panels, including the zero boundary."""
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "inverse"
        src = Path(__file__).resolve().with_name("mixed_logit_inverse.rs")
        subprocess.run(["rustc", "--edition=2021", "-O", src, "-o", exe], check=True)
        for sigma in (0.25, 1.05, 1.75, 2.25):
            errors = []
            boundary = 0
            for seed in range(610, 630):
                data = blp.panel(seed, sigma=sigma)
                with blp.compiled_inverse("Rust", *data[2:], rust_worker=exe) as inv:
                    target = fit(data, "grid", inv, 64)[1][0][0]
                    row = []
                    for mode in ("second", "fourth", "refine"):
                        coef, se, *_ = fit(data, mode, inv)[1]
                        row.append(abs(coef[0] - target))
                    boundary += se is None
                    errors.append(row)
            print(
                "sigma",
                sigma,
                "mean absolute gaps from 64 cells (second, fourth, refined)",
                np.mean(errors, axis=0),
                "max refined gap",
                np.max(errors, axis=0)[2],
                "refined boundary fits",
                boundary,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=601)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument(
        "--stress", action="store_true", help="run the separate 80-panel check only"
    )
    parser.add_argument(
        "--pyblp", action="store_true", help="time and check both stages against PyBLP"
    )
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    check_cells()
    if args.stress:
        stress()
        return
    data = blp.panel(args.seed)
    _, _, x, s = data
    a, b = relaxed(data)
    print("seed", args.seed, "free a, b, b-a²", a, b, b - a * a)
    print("method, median ms, panel calls, final coefficients, objective, max share error")
    with blp.compiled_inverse("Rust", x, s) as inv:
        # Check the local coefficients against actual inversions before timing.
        d0, L, H = expansion(x, s).T
        for t in (0.04, 0.08):
            blp.check(d0 + t**2 * L + t**4 * H, inv(t)[0], t**6)
        calls = 0

        def counted(t):
            nonlocal calls
            calls += 1
            return inv(t)

        for mode, k in [
            ("second", 0),
            ("fourth", 0),
            ("grid", 4),
            ("grid", 16),
            ("grid", 64),
            ("refine", 0),
            ("baseline", 0),
        ]:
            calls = 0

            def run():
                if mode == "baseline":
                    return blp.fit(data, counted)
                return fit(data, mode, counted, k)

            stages, ms = blp.timed(run, args.repeats)
            coef, _, value, d, _, _ = stages[-1]
            error = np.max(np.abs(blp.shares(d, x, coef[0]) - s))
            print(
                mode + str(k or ""), round(ms, 4), calls // (args.repeats + 1), coef, value, error
            )
            if mode == "refine":
                refined = stages
    references = [("baseline", stages)]
    if args.pyblp:
        _, solve = blp.reference(data)
        ref, ms = blp.timed(solve, args.repeats)
        print("PyBLP", round(ms, 4), ref[-1][0], ref[-1][2])
        references.append(("PyBLP", ref))
    for name, reference in references:
        for i, (a, b) in enumerate(zip(refined, reference, strict=True), 1):
            gaps = [
                blp.check(u, v, tol)
                for u, v, tol in zip(a, b, [1e-5, 1e-5, 1e-6, 1e-5, 1e-7, 1e-5], strict=True)
            ]
            print(
                name,
                "vs refined",
                i,
                "coefficient, SE, criterion, utility, moment, weight gaps",
                *gaps,
            )


if __name__ == "__main__":
    main()
