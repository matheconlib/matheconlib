"""Exact finite regression contracts for #397 package 1; not Lean proofs.
Run: python3 -m unittest discover -s docs -p test_scoring_rule_affine.py -v
"""
from fractions import Fraction as F
from itertools import product
import unittest


def expected(p, section):
    return sum((weight * section(y) for y, weight in enumerate(p)), F(0))


def binary(p):
    return (1 - p, p)


def brier(q, y):
    return 1 - 2 * (q - y)**2


class AffineContracts(unittest.TestCase):
    def test_linearity_and_regret_all_scale_signs(self):
        grid = [F(i, 8) for i in range(9)]
        offsets = list(product(map(F, (-2, 0, 3)), repeat=2))
        scales = list(map(F, (-2, 0, 1))) + [F(1, 3), F(7, 2)]
        count = 0
        for p, q, a, b in product(grid, grid, scales, offsets):
            law = binary(p)
            t = lambda r, y: a * brier(r, y) + b[y]
            original = expected(law, lambda y: brier(q, y))
            transformed = expected(law, lambda y: t(q, y))
            self.assertEqual(transformed, a * original + expected(law, lambda y: b[y]))
            self.assertEqual(expected(law, lambda y: t(p, y)) - transformed, a * 2 * (p-q)**2)
            count += 1
        self.assertEqual(count, 3645)

    def test_preservation_and_reflection_arbitrary_tables(self):
        # Two admissible laws with full support, indexed by their report.
        laws = [binary(F(1, 4)), binary(F(3, 4))]
        for entries in product(map(F, (-1, 0, 1)), repeat=4):
            scores = [entries[:2], entries[2:]]
            base = [[expected(p, lambda y: row[y]) for row in scores] for p in laws]
            for a, b in product((F(1, 3), F(2)), product(map(F, (-1, 1)), repeat=2)):
                shifted = [[expected(p, lambda y: a*row[y] + b[y]) for row in scores] for p in laws]
                for i, j, k in product(range(2), repeat=3):
                    self.assertEqual(base[i][j] <= base[i][k], shifted[i][j] <= shifted[i][k])
                    self.assertEqual(base[i][j] < base[i][k], shifted[i][j] < shifted[i][k])
                for strict in (False, True):
                    def proper(matrix):
                        return all(matrix[i][i] > matrix[i][j] if strict else matrix[i][i] >= matrix[i][j]
                                   for i, j in product(range(2), repeat=2) if i != j)
                    self.assertEqual(proper(base), proper(shifted))

    def test_market_offset(self):
        grid = [F(i, 4) for i in range(5)]
        for p, r, q in product(grid, repeat=3):
            law = binary(p)
            pay = lambda report, y: brier(report, y) - brier(r, y)
            truthful = expected(law, lambda y: pay(p, y))
            self.assertEqual(truthful, 2*(p-r)**2)
            self.assertEqual(truthful - expected(law, lambda y: pay(q, y)), 2*(p-q)**2)
            self.assertTrue(all(pay(r, y) == 0 for y in range(2)))

    def test_nonlinear_counterexample_exact(self):
        p, q = F(3, 4), F(7, 8)
        law = binary(p)
        self.assertEqual(expected(law, lambda y: brier(p, y)), F(5, 8))
        self.assertEqual(expected(law, lambda y: brier(q, y)), F(19, 32))
        honest = expected(law, lambda y: brier(p, y)**3)
        false = expected(law, lambda y: brier(q, y)**3)
        self.assertEqual(honest, F(257, 512))
        self.assertEqual(false, F(21115, 32768))
        self.assertEqual(false - honest, F(4667, 32768))
        # Both truthful comparisons on the two-law domain before cubing.
        self.assertGreater(expected(binary(q), lambda y: brier(q, y)),
                           expected(binary(q), lambda y: brier(p, y)))

    def test_zero_negative_scale_and_report_dependent_offset(self):
        p, q = F(1, 4), F(3, 4)
        law = binary(p)
        for a in (F(0), F(-1)):
            gap = expected(law, lambda y: a*(brier(p,y)-brier(q,y)))
            self.assertEqual(gap, a/2)
        # Adding a report-dependent unit bonus to q destroys propriety.
        self.assertGreater(expected(law, lambda y: brier(q,y)+1),
                           expected(law, lambda y: brier(p,y)))


if __name__ == '__main__':
    unittest.main()
