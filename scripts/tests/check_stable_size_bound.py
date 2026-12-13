#!/usr/bin/env python3
"""Finite controls for the stable-outcome size bound.

Positive: the tight 2x2 market attains |Y| + |A cap Y| = 2|A|.
Falsifiers: dropping substitutability (max-remove seller) or the law of
aggregate demand (crowd-out buyer) gives stable size 1 vs IR size n > 2,
so the bound fails; a strengthened factor < 2 also fails on the tight case.
Boundary: n = 2 in both families does not violate the bound.
"""
from itertools import combinations


def subsets(s):
    s = list(s)
    for r in range(len(s) + 1):
        yield from (frozenset(c) for c in combinations(s, r))


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# Tight market: contracts 0=m1w1, 1=m1w2, 2=m2w1; A={0}, Y={1,2}.
A, Y = frozenset({0}), frozenset({1, 2})
check(len(Y) + len(A & Y) == 2 * len(A), "tight equality")
check(not (len(Y) + len(A & Y) <= 1 * len(A)), "factor 1 falsifier")


def max_remove(S):
    # contracts: None = special, ints = rivals; reject max rival if None present
    if None in S and len(S) > 1:
        return S - {max(x for x in S if x is not None)}
    return S


def crowd_out(S):
    return frozenset({None}) if None in S else S


for n in range(1, 7):
    contracts = frozenset({None} | set(range(n)))
    rivals = frozenset(range(n))
    for name, choice in [("max_remove", max_remove), ("crowd_out", crowd_out)]:
        # IR of A={None} and Y=rivals for the choosing side
        check(choice(frozenset({None})) == frozenset({None}), f"{name} IR A n={n}")
        check(choice(rivals) == rivals, f"{name} IR Y n={n}")
        # No blocking set: every nonempty Z of rivals loses a contract
        for Z in subsets(rivals):
            if Z:
                check(not Z <= choice(Z | {None}), f"{name} blocks n={n} Z={Z}")
        # Bound holds iff n <= 2 (boundary), fails for n >= 3 (falsifier)
        bound = len(rivals) + 0 <= 2 * 1
        check(bound == (n <= 2), f"{name} bound boundary n={n}")
    # max_remove satisfies LAD (size monotone), crowd_out does not for n>=2
    for S in subsets(contracts):
        for T in subsets(contracts):
            if S <= T:
                check(len(max_remove(S)) <= len(max_remove(T)),
                      f"max_remove LAD n={n}")
    if n >= 2:
        check(len(crowd_out(rivals)) > len(crowd_out(contracts)),
              f"crowd_out LAD falsifier n={n}")
    # max_remove is not substitutable for n>=2 (Chernoff fails)
    if n >= 2:
        W, V = frozenset({None, 0}), frozenset({None, 0, 1})
        check(not (max_remove(V) & W) <= max_remove(W),
              f"max_remove substitutability falsifier n={n}")

print("PASS stable size bound controls")
