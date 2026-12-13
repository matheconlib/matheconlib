#!/usr/bin/env python3
"""Exact rational checker for state-dependent (eventual) discounting.

Finite core matching Stachurski-Zhang: discount beta(s) >= 0 may exceed 1;
eventual discounting at horizon n is sup_s E_s[prod_{i<n} beta(s_i)] < 1.
With action-dependent transitions the expectation must be uniform over
action sequences: B_0 = 1, B_{n+1}(s) = beta(s) * max_a sum_s' Q(s,a,s') B_n(s').
For a fixed policy pi, B^pi_n(s) is the row sum of (diag(beta) Q_pi)^n.

Modes: default verifies; --falsify checks mutated claims are rejected.
Explicit raises only (no bare asserts), so python3 -O behaves identically.
"""
import sys
from fractions import Fraction as F


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def bound(beta, Q, n):
    """Uniform-over-actions eventual-discount bound B_n (exact Fractions).
    Q[s] = list over actions of distributions over next states."""
    B = [F(1)] * len(beta)
    for _ in range(n):
        B = [beta[s] * max(sum(Q[s][a][t] * B[t] for t in range(len(beta)))
                            for a in range(len(Q[s])))
             for s in range(len(beta))]
    return B


def policy_bound(beta, Q, pi, n):
    B = [F(1)] * len(beta)
    for _ in range(n):
        B = [beta[s] * sum(Q[s][pi[s]][t] * B[t] for t in range(len(beta)))
             for s in range(len(beta))]
    return B


def mat_pow_row_sums(beta, Q, pi, n):
    m = len(beta)
    A = [[beta[s] * Q[s][pi[s]][t] for t in range(m)] for s in range(m)]
    P = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    for _ in range(n):
        P = [[sum(A[i][k] * P[k][j] for k in range(m)) for j in range(m)]
             for i in range(m)]
    return [sum(row) for row in P]


# Example 1: beta = (2, 0), deterministic swap. beta > 1 allowed.
BETA1 = [F(2), F(0)]
Q_SWAP = [[[F(0), F(1)]], [[F(1), F(0)]]]
# Example 2 (equality boundary): beta = 1, Q = I. rho = 1, B_n = 1 always.
BETA2 = [F(1), F(1)]
Q_ID = [[[F(1), F(0)]], [[F(0), F(1)]]]
# Example 3 (action dependence): state 0 may go safe (->1) or risky (self).
Q_ACT = [[[F(0), F(1)], [F(1), F(0)]], [[F(1), F(0)]]]


def verify():
    check(bound(BETA1, Q_SWAP, 1) == [F(2), F(0)], "B_1 swap")
    check(bound(BETA1, Q_SWAP, 2) == [F(0), F(0)], "B_2 swap: eventual")
    # One step is NOT a contraction: |Tv - Tw| at s=0 can be 2|v-w|.
    check(bound(BETA1, Q_SWAP, 1)[0] == 2, "one-step factor 2")
    for n in range(6):
        check(bound(BETA2, Q_ID, n) == [F(1), F(1)], f"equality B_{n}=1")
    # Fixed-policy bound = row sums of (diag beta Q_pi)^n, all examples.
    for beta, Q, pi in [(BETA1, Q_SWAP, [0, 0]), (BETA2, Q_ID, [0, 0]),
                        (BETA1, Q_ACT, [0, 0]), (BETA1, Q_ACT, [1, 0])]:
        for n in range(7):
            check(policy_bound(beta, Q, pi, n)
                  == mat_pow_row_sums(beta, Q, pi, n),
                  f"policy bound != row sum n={n}")
            # Uniform bound dominates every policy bound.
            ub, pb = bound(beta, Q, n), policy_bound(beta, Q, pi, n)
            check(all(p <= u for p, u in zip(pb, ub)), "uniform < policy")
    # Action-dependence gap: safe policy eventually discounts, uniform does not.
    check(policy_bound(BETA1, Q_ACT, [0, 0], 2) == [F(0), F(0)], "safe pi")
    check(bound(BETA1, Q_ACT, 2)[0] == 4, "uniform B_2(0)=4 via risky action")
    check(bound(BETA1, Q_ACT, 5)[0] == 32, "uniform B_5(0)=2^5")
    print("PASS verify: beta>1 eventual at n=2 (B_2=0) but one-step factor 2; "
          "equality rho=1 gives B_n=1; policy bound = row sums of "
          "(diag beta Q_pi)^n; uniform bound dominates policies")


def falsify():
    # Mutation 1: beta(s) <= 1 for all s is necessary. False (example 1).
    check(max(BETA1) > 1 and max(bound(BETA1, Q_SWAP, 2)) < 1,
          "beta>1 eventual example missing")
    # Mutation 2: equality rho = 1 suffices (<= instead of <). False.
    check(all(max(bound(BETA2, Q_ID, n)) == 1 for n in range(6)),
          "equality case unexpectedly contracts")
    # Mutation 3: checking one (safe) policy suffices under action-dependent
    # transitions, i.e. transplanting rho(diag beta Q)<1 without exogeneity.
    check(max(policy_bound(BETA1, Q_ACT, [0, 0], 2)) < 1
          and max(bound(BETA1, Q_ACT, 2)) >= 1,
          "action-dependence counterexample missing")
    # Mutation 4: one-step contraction is necessary for eventual. False.
    check(max(bound(BETA1, Q_SWAP, 1)) >= 1
          and max(bound(BETA1, Q_SWAP, 2)) < 1,
          "eventual-without-one-step example missing")
    print("PASS falsify: beta<=1 necessity, equality-suffices, "
          "single-policy transplant, and one-step necessity all rejected")


if __name__ == "__main__":
    if "--falsify" in sys.argv[1:]:
        falsify()
    else:
        verify()
