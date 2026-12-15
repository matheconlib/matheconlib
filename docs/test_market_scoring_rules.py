"""Exact-arithmetic regression contracts for roadmap #397, package 38.

Independent reference model, not a Lean proof or a production market engine.
Run: python3 -m unittest discover -s docs -p test_market_scoring_rules.py
"""
from fractions import Fraction as F
from itertools import product
import unittest


def simplex(n, denominator):
    for counts in product(range(denominator + 1), repeat=n):
        if sum(counts) == denominator:
            yield tuple(F(c, denominator) for c in counts)


def score(q, y):
    return 2 * q[y] - sum(x * x for x in q)


def payment(r, q, y):
    return score(q, y) - score(r, y)


def expected(p, reward):
    return sum(p[y] * reward(y) for y in range(len(p)))


def regret(p, q):
    return sum((x - z) ** 2 for x, z in zip(p, q, strict=True))


def binary(q):
    return (1 - q, q)


class MarketScoringContracts(unittest.TestCase):
    def test_exact_incentive_gap_and_unique_truth(self):
        for n in (1, 2, 3, 4):
            grid = list(simplex(n, 4))
            for p, r, q in product(grid, repeat=3):
                actual = expected(p, lambda y: payment(r, q, y))
                truthful = expected(p, lambda y: payment(r, p, y))
                self.assertEqual(actual, regret(p, r) - regret(p, q))
                self.assertEqual(truthful - actual, regret(p, q))
                self.assertEqual(actual == truthful, q == p)

    def test_sharp_subsidy_and_uniform_minimax(self):
        for n in (1, 2, 3, 4):
            vertices = [tuple(F(i == y) for i in range(n)) for y in range(n)]
            uniform = (F(1, n),) * n
            grid = list(simplex(n, 4)) + [uniform]
            for r in grid:
                bound = 1 + sum(x * x for x in r) - 2 * min(r)
                self.assertGreaterEqual(bound, 1 - F(1, n))
                self.assertEqual(bound == 1 - F(1, n), r == uniform)
                for y in range(n):
                    self.assertEqual(payment(r, vertices[y], y), 1 - score(r, y))
                    for q in grid:
                        self.assertLessEqual(payment(r, q, y), bound)
                self.assertEqual(max(payment(r, v, y) for y, v in enumerate(vertices)), bound)

    def test_paths_and_round_trips(self):
        grid = list(simplex(2, 4))
        for length in range(1, 6):
            for path in product(grid, repeat=length):
                for y in range(2):
                    legs = [payment(r, q, y) for r, q in zip(path, path[1:])]
                    self.assertEqual(sum(legs), payment(path[0], path[-1], y))
        a, b = binary(F(0)), binary(F(1))
        legs = [payment(a, b, 1), payment(b, a, 1)] * 10
        self.assertEqual(sum(legs), 0)
        self.assertEqual(sum(max(x, 0) for x in legs), 20)

    def test_documented_binary_cases(self):
        p, r = binary(F(7, 10)), binary(F(2, 5))
        cases = [(F(2, 5), 0, 0, 0), (F(3, 5), F(2, 5), -F(2, 5), F(4, 25)),
                 (F(7, 10), F(27, 50), -F(33, 50), F(9, 50)),
                 (F(9, 10), F(7, 10), -F(13, 10), F(1, 10)),
                 (F(1), F(18, 25), -F(42, 25), 0)]
        for q, yes, no, ev in cases:
            report = binary(q)
            self.assertEqual(payment(r, report, 1), yes)
            self.assertEqual(payment(r, report, 0), no)
            self.assertEqual(expected(p, lambda y: payment(r, report, y)), ev)

    def test_assumption_failures(self):
        p, r, q = map(binary, (F(7, 10), F(2, 5), F(3, 5)))
        # Concave increasing utility on the relevant payoff range [-2, 2].
        utility = lambda x: x - x * x / 4
        honest_utility = expected(p, lambda y: utility(payment(r, p, y)))
        alternative_utility = expected(p, lambda y: utility(payment(r, q, y)))
        self.assertEqual(honest_utility, F(963, 10000))
        self.assertEqual(alternative_utility, F(3, 25))
        self.assertGreater(alternative_utility, honest_utility)
        # A trade-only fixed fee can make abstention better than truth.
        self.assertLess(expected(p, lambda y: payment(r, p, y)) - F(1, 5), 0)
        # A constant weakly proper score does not uniquely elicit beliefs.
        self.assertNotEqual(p, q)
        constant_score = lambda report, y: F(3, 2)
        self.assertEqual(expected(p, lambda y: constant_score(p, y)),
                         expected(p, lambda y: constant_score(q, y)))
        # Excluding the true belief leaves the closest admissible report optimal.
        admissible = [binary(F(1, 2)), q, binary(F(1))]
        self.assertNotIn(p, admissible)
        self.assertEqual(max(admissible, key=lambda z: expected(p, lambda y: payment(r, z, y))), q)

    def test_dynamic_response_counterexample(self):
        p, r = binary(F(7, 10)), binary(F(2, 5))

        def total(q):
            response = (q[1], q[0])
            return expected(p, lambda y: payment(r, q, y) + payment(response, p, y))

        self.assertEqual(total(p), F(1, 2))
        self.assertEqual(total(binary(F(1))), F(49, 50))
        self.assertGreater(total(binary(F(1))), total(p))

    def test_restricted_reports_can_tie_or_lack_optimum(self):
        p, r = binary(F(1, 2)), binary(F(1, 4))
        a, b = binary(F(1, 4)), binary(F(3, 4))
        value = lambda q: expected(p, lambda y: payment(r, q, y))
        self.assertEqual(value(a), value(b))
        # Sequence in the open feasible interval (0, 1/2) approaches the
        # excluded truth; every term improves on its predecessor.
        sequence = [binary(F(1, 2) - F(1, k)) for k in range(3, 12)]
        for a, b in zip(sequence, sequence[1:]):
            self.assertLess(value(a), value(b))
        self.assertTrue(all(value(q) < value(p) for q in sequence))

    def test_general_score_telescoping_and_offset_cancellation(self):
        # Arbitrary score table, deliberately not proper.
        table = ((F(3), F(-2)), (F(4), F(-5)), (F(-1), F(6)))
        p = binary(F(1, 3))
        for r, q in product(range(3), repeat=2):
            actual = expected(p, lambda y: table[q][y] - table[r][y])
            self.assertEqual(actual, expected(p, lambda y: table[q][y])
                             - expected(p, lambda y: table[r][y]))
            for y in range(2):
                offset = (F(-7), F(11))[y]
                self.assertEqual((3 * table[q][y] + offset) - (3 * table[r][y] + offset),
                                 3 * (table[q][y] - table[r][y]))
                for t in range(3):
                    self.assertEqual((table[q][y] - table[r][y]) + (table[t][y] - table[q][y]),
                                     table[t][y] - table[r][y])


if __name__ == '__main__':
    unittest.main()
