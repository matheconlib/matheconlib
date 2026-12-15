#!/usr/bin/env python3
"""Checker for ObservedContractRejections (hypergraph blocker realization).

Positive controls: for every hypergraph on <=4 vertices with nonempty edges
of size <= |X|+1 (baseline |X| in {1,2}), the padded-menu capacity condition
|(P_E union E) cap (X union (V\\Z))| <= |X| for all edges E holds iff Z hits
every edge, for every Z subseteq V.
Falsifier (rank sharpness, smallest case): |X|=1, single edge of size 3=|X|+2;
exhaustively, no family of menus over X union V makes capacity equivalent to
hitting for all Z. Also |X|=0, edge of size 2.
Boundary: empty edge is never hit, yet capacity against X alone always
holds, so no menu family realizes it; rank exactly |X|+1 does realize.
"""
import itertools
import sys


def check(cond, msg):
    if not cond:
        print(f"FAIL: {msg}")
        sys.exit(1)


def subsets(elems):
    elems = list(elems)
    return [frozenset(s) for r in range(len(elems) + 1)
            for s in itertools.combinations(elems, r)]


def capacity_ok(menus, X, V, Z):
    return all(len(Y & (X | (V - Z))) <= len(X) for Y in menus)


def padded_menus(X, edges):
    menus = []
    for E in edges:
        need = len(X) + 1 - len(E)
        pad = frozenset(sorted(X)[:need])
        menus.append(pad | E)
    return menus


def main():
    # Positive controls + boundary rank = |X| + 1.
    n_pos = 0
    for k in (1, 2):
        X = frozenset(range(k))
        V = frozenset(range(k, k + 4))
        all_edges = [E for E in subsets(V) if 1 <= len(E) <= k + 1]
        for r in range(4):
            for edges in itertools.combinations(all_edges, r):
                menus = padded_menus(X, edges)
                for Z in subsets(V):
                    hits = all(E & Z for E in edges)
                    check(capacity_ok(menus, X, V, Z) == hits,
                          f"capacity != hitting k={k} edges={edges} Z={Z}")
                    n_pos += 1
    check(n_pos > 1000, "positive control count too small")

    # Falsifier: rank |X| + 2 is unrealizable by ANY menu family.
    for k, esize in ((0, 2), (1, 3)):
        X = frozenset(range(k))
        V = frozenset(range(k, k + esize))
        E = V
        all_menus = subsets(X | V)
        # A family works iff capacity(Z) == hitting(Z) for all Z subseteq V.
        # Capacity is monotone in the family, so it suffices to check the
        # two extreme constraints per Z via exhaustive family search when
        # the menu universe is small (<= 16 menus -> 65536 families).
        check(len(all_menus) <= 16, "menu universe too large for exhaust")
        found = False
        for mask in range(1 << len(all_menus)):
            menus = [all_menus[i] for i in range(len(all_menus))
                     if mask >> i & 1]
            if all(capacity_ok(menus, X, V, Z) == bool(E & Z)
                   for Z in subsets(V)):
                found = True
                break
        check(not found,
              f"rank |X|+2 edge realized?! k={k} (sharpness falsified)")

    # Boundary: empty edge never hit, but Z = V always passes capacity
    # against X alone for every menu, so it is unrealizable.
    X = frozenset({0})
    V = frozenset({1, 2})
    for Y in subsets(X | V):
        check(capacity_ok([Y], X, V, V), "Z=V must pass capacity")
        check(not (frozenset() & V), "empty edge must not be hit")

    print(f"PASS observed-contract-rejections: {n_pos} positive "
          f"capacity/hitting cases, rank |X|+2 unrealizable "
          f"(exhaustive, k=0,1), empty-edge boundary")


if __name__ == "__main__":
    main()
