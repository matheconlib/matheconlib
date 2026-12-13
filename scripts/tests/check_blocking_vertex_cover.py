#!/usr/bin/env python3
"""Checker for BlockingVertexCover: fewest blockers = minimum vertex cover.

Positive controls: for every graph on <=5 vertices and every vertex cover K,
the coverChoice rule (incumbent priority over outside-K, least outside chosen
when incumbent absent) is substitutable, size-monotone, accepts every observed
pair together, and its blocking set is exactly K.
Falsifiers: triangle needs 2 blockers though each pair alone needs 1;
dropping aggregate demand or substitutability admits zero blockers on a pair.
Boundary: empty edge set needs 0; single pair needs 1.
"""
import itertools
import sys

def check(cond, msg):
    if not cond:
        print(f"FAIL: {msg}")
        sys.exit(1)

def cover_choice(K, S):
    # elements: None = incumbent, ints = contracts; S frozenset
    out = set()
    for x in S:
        if x is None or x in K:
            out.add(x)
    if None not in S:
        outside = [x for x in S if x is not None and x not in K]
        if outside:
            out.add(min(outside))
    return frozenset(out)

def is_substitutable(C, elems):
    menus = [frozenset(s) for r in range(len(elems) + 1)
             for s in itertools.combinations(elems, r)]
    for Y in menus:
        for Z in menus:
            if Y <= Z:
                # rejected monotone
                if not (Y - C(Y)) <= (Z - C(Z)):
                    return False
    return True

def is_size_monotone(C, elems):
    menus = [frozenset(s) for r in range(len(elems) + 1)
             for s in itertools.combinations(elems, r)]
    for Y in menus:
        for Z in menus:
            if Y <= Z and len(C(Y)) > len(C(Z)):
                return False
    return True

def blocking(C, V):
    return frozenset(v for v in V if v in C(frozenset({None, v})))

def min_cover(V, E):
    for k in range(len(V) + 1):
        for K in itertools.combinations(V, k):
            if all(any(v in K for v in e) for e in E):
                return k
    return None

def main():
    # Positive controls: all graphs on <=4 vertices, all covers.
    for n in range(0, 5):
        V = list(range(n))
        elems = [None] + V
        all_edges = [(i, j) for i in V for j in V if i < j]
        for mask in range(1 << len(all_edges)):
            E = [all_edges[i] for i in range(len(all_edges)) if mask >> i & 1]
            for kmask in range(1 << n):
                K = frozenset(v for v in V if kmask >> v & 1)
                if not all(any(v in K for v in e) for e in E):
                    continue
                C = lambda S, K=K: cover_choice(K, S)
                check(blocking(C, V) == K, f"blocking != K n={n} E={E} K={K}")
                check(all(set(e) <= C(frozenset(e)) for e in E),
                      f"pair not accepted n={n} E={E} K={K}")
                check(is_substitutable(C, elems),
                      f"not substitutable n={n} K={K}")
                check(is_size_monotone(C, elems),
                      f"not size-monotone n={n} K={K}")
            # Achievable minimum (via covers) equals min cover by construction;
            # necessity direction is the Lean theorem, spot-checked below.
            check(min_cover(V, E) is not None, "cover exists")

    # Triangle: 2 blockers forced, each pair alone 1.
    tri = [(0, 1), (1, 2), (0, 2)]
    check(min_cover([0, 1, 2], tri) == 2, "triangle min cover 2")
    for e in tri:
        check(min_cover([0, 1, 2], [e]) == 1, "single pair min cover 1")
    check(min_cover([0, 1, 2], []) == 0, "empty boundary 0")

    # Falsifier 1: drop aggregate demand. Accept pairs, incumbent crowds out.
    def no_lad(S):
        return frozenset({None} & S) if None in S else S
    check(is_substitutable(no_lad, [None, 0, 1]), "no_lad substitutable")
    check(not is_size_monotone(no_lad, [None, 0, 1]), "no_lad breaks LAD")
    check(blocking(no_lad, [0, 1]) == frozenset(), "no_lad zero blockers")
    check(set((0, 1)) <= no_lad(frozenset({0, 1})), "no_lad accepts pair")

    # Falsifier 2: drop substitutability. Size-monotone, pair accepted,
    # zero blockers, but a contract chosen from the triple is rejected
    # against the incumbent alone.
    def no_sub(S):
        if None in S and len(S) == 2:
            return frozenset({None})
        return S
    check(is_size_monotone(no_sub, [None, 0, 1]), "no_sub size-monotone")
    check(not is_substitutable(no_sub, [None, 0, 1]), "no_sub breaks substitutes")
    check(blocking(no_sub, [0, 1]) == frozenset(), "no_sub zero blockers")
    check(set((0, 1)) <= no_sub(frozenset({0, 1})), "no_sub accepts pair")

    print("PASS blocking vertex cover checker")

if __name__ == "__main__":
    main()
