#!/usr/bin/env python3
"""Synthetic bootstrap for the bounded-exclusion demand example.

The Lean development proves the sharp population identified set, not bootstrap
coverage. This illustration conditions resampling on both instrument groups
being present and a nonzero first stage. Only the standard library is used.

Usage: python3 docs/bounded_exclusion_bootstrap.py [--n N] [--reps B] [--seed S]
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
    """Finite interval for a nonzero first stage and nonnegative bound."""
    if not all(map(math.isfinite, (dp, dq, delta))) or dp == 0 or delta < 0:
        raise ValueError("finite contrasts, nonzero first stage and nonnegative bound required")
    wald = dq / dp
    half = delta / abs(dp)
    lo, hi = wald - half, wald + half
    if not all(map(math.isfinite, (lo, hi))):
        raise ValueError("identified interval exceeds floating-point range")
    return lo, hi


def bootstrap_contrasts(data, reps, rng, max_attempts=None):
    """Shared accepted contrasts and counts of each rejected resample type."""
    if len(data) < 2 or reps < 2:
        raise ValueError("sample size and resample count must both be at least two")
    if max_attempts is None:
        max_attempts = 100 * reps
    if max_attempts < reps:
        raise ValueError("attempt limit must be at least the requested resample count")
    draws = []
    missing = zero = 0
    for _ in range(max_attempts):
        sample = [data[rng.randrange(len(data))] for _ in data]
        c = contrasts(sample)
        if c is None:
            missing += 1
        elif not all(map(math.isfinite, c)):
            raise ValueError("nonfinite bootstrap contrast")
        elif c[0] == 0:
            zero += 1
        else:
            draws.append(c)
            if len(draws) == reps:
                return draws, missing, zero
    raise ValueError(f"attempt limit exhausted: {len(draws)} accepted, "
                     f"{missing} missing-group, {zero} zero-first-stage resamples")


def ols_slope(rows):
    ps = [p for _, p, _ in rows]
    qs = [q for _, _, q in rows]
    mp, mq = statistics.fmean(ps), statistics.fmean(qs)
    sxy = sum((p - mp) * (q - mq) for p, q in zip(ps, qs))
    sxx = sum((p - mp) ** 2 for p in ps)
    if sxx == 0:
        raise ValueError("OLS slope undefined: no price variation")
    return sxy / sxx


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, default=1000, help="sample size")
    parser.add_argument("--reps", type=int, default=2000, help="bootstrap resamples")
    parser.add_argument("--seed", type=int, default=311, help="random seed")
    args = parser.parse_args()
    if args.n < 2 or args.reps < 2:
        parser.error("--n and --reps must both be at least two")

    rng = random.Random(args.seed)
    data = simulate(args.n, rng)
    try:
        c = contrasts(data)
        if c is None:
            raise ValueError("original sample is missing an instrument group")
        dp, dq = c
        wald, _ = endpoints(dp, dq, 0)
        ols = ols_slope(data)
        draws, missing, zero = bootstrap_contrasts(data, args.reps, rng)
        results = []
        for delta in BOUNDS:
            lo, hi = endpoints(dp, dq, delta)
            boot = [endpoints(bp, bq, delta) for bp, bq in draws]
            results.append((delta, lo, hi, statistics.stdev(b[0] for b in boot),
                            statistics.stdev(b[1] for b in boot)))
    except ValueError as exc:
        parser.error(str(exc))

    print(f"n = {args.n}, bootstrap resamples = {args.reps}, seed = {args.seed}")
    print(f"first stage dP = {dp:.4f}, reduced form dQ = {dq:.4f}, Wald = {wald:.4f}")
    print(f"OLS slope (biased by endogeneity) = {ols:.4f}")
    print(f"rejected resamples: missing group = {missing}, zero first stage = {zero}")
    print()
    print("| delta | lower | upper | bootstrap SD (lower) | bootstrap SD (upper) |")
    print("| --- | --- | --- | --- | --- |")
    for delta, lo, hi, sd_lo, sd_hi in results:
        print(f"| {delta:g} | {lo:.4f} | {hi:.4f} | {sd_lo:.4f} | {sd_hi:.4f} |")


if __name__ == "__main__":
    main()
