#!/usr/bin/env python3
"""Synthetic bootstrap for the bounded-exclusion demand example.

This script accompanies MathEconLibExamples/Econometrics/BoundedExclusion.lean.
It is a numerical illustration and is not checked by Lean. For each sample it
computes the plug-in identified set

    [W - delta / |dP|, W + delta / |dP|],   W = dQ / dP,

where dP and dQ are differences of instrument-group sample means. Lean proves
that this formula is the sharp identified set for any law with a nonzero first
stage, and that under an empirical law the group means are sample group
averages (`identifiedSlopes_eq_Icc`, `empirical_groupMean`).

Synthetic design (population first stage 1, reduced form -2, slope -2):

    Z ~ Bernoulli(1/2),  v ~ N(0, 1),  e ~ N(0, 1),
    u = 0.5 * v + 0.5 * e     (price is endogenous: corr(u, v) > 0),
    P = 1 + Z + v,
    Q = 3 - 2 * P + u.

The same bootstrap resamples are used for every bound. A resample that misses
an instrument value has no plug-in estimate and is redrawn.

Usage: python3 docs/bounded_exclusion_bootstrap.py [--n N] [--reps B] [--seed S]
Only the Python standard library is used.
"""

import argparse
import math
import random
import statistics

BOUNDS = (0.0, 1.0, 2.0)


def simulate(n, rng):
    data = []
    for _ in range(n):
        z = 1 if rng.random() < 0.5 else 0
        v = rng.gauss(0.0, 1.0)
        u = 0.5 * v + 0.5 * rng.gauss(0.0, 1.0)
        p = 1.0 + z + v
        q = 3.0 - 2.0 * p + u
        data.append((z, p, q))
    return data


def contrasts(rows):
    """Return (dP, dQ), or None if an instrument value is missing."""
    groups = {0: [], 1: []}
    for z, p, q in rows:
        groups[z].append((p, q))
    if not groups[0] or not groups[1]:
        return None

    def mean(xs):
        return sum(xs) / len(xs)

    dp = mean([p for p, _ in groups[1]]) - mean([p for p, _ in groups[0]])
    dq = mean([q for _, q in groups[1]]) - mean([q for _, q in groups[0]])
    return dp, dq


def endpoints(dp, dq, delta):
    wald = dq / dp
    half = delta / abs(dp)
    return wald - half, wald + half


def ols_slope(rows):
    ps = [p for _, p, _ in rows]
    qs = [q for _, _, q in rows]
    mp, mq = statistics.fmean(ps), statistics.fmean(qs)
    sxy = sum((p - mp) * (q - mq) for p, q in zip(ps, qs))
    sxx = sum((p - mp) ** 2 for p in ps)
    return sxy / sxx


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, default=1000, help="sample size")
    parser.add_argument("--reps", type=int, default=2000, help="bootstrap resamples")
    parser.add_argument("--seed", type=int, default=311, help="random seed")
    args = parser.parse_args()

    rng = random.Random(args.seed)
    data = simulate(args.n, rng)
    dp, dq = contrasts(data)

    draws = []
    while len(draws) < args.reps:
        resample = [data[rng.randrange(args.n)] for _ in range(args.n)]
        c = contrasts(resample)
        if c is not None:
            draws.append(c)

    print(f"n = {args.n}, bootstrap resamples = {args.reps}, seed = {args.seed}")
    print(f"first stage dP = {dp:.4f}, reduced form dQ = {dq:.4f}, Wald = {dq / dp:.4f}")
    print(f"OLS slope (biased by endogeneity) = {ols_slope(data):.4f}")
    print()
    print("| delta | lower | upper | bootstrap SD (lower) | bootstrap SD (upper) |")
    print("| --- | --- | --- | --- | --- |")
    for delta in BOUNDS:
        lo, hi = endpoints(dp, dq, delta)
        boot = [endpoints(bp, bq, delta) for bp, bq in draws]
        sd_lo = statistics.stdev(b[0] for b in boot)
        sd_hi = statistics.stdev(b[1] for b in boot)
        print(f"| {delta:g} | {lo:.4f} | {hi:.4f} | {sd_lo:.4f} | {sd_hi:.4f} |")
    assert math.isfinite(dp) and dp != 0.0


if __name__ == "__main__":
    main()
