"""Exact-arithmetic checks of the contrast-box formula (not Lean verification)."""

from fractions import Fraction as F
from itertools import product
import unittest


def compatible(p_hat, q_hat, ep, eq, delta, beta):
    """Division-free scalar membership criterion for nonnegative radii."""
    return abs(q_hat - beta * p_hat) <= delta + eq + abs(beta) * ep


def corner_compatible(p_hat, q_hat, ep, eq, delta, beta):
    """Independent oracle: the affine residual ranges between corner extrema."""
    corners = [q - beta * p for p, q in product(
        (p_hat - ep, p_hat + ep), (q_hat - eq, q_hat + eq))]
    return min(corners) <= delta and max(corners) >= -delta


class ContrastBoxTests(unittest.TestCase):
    def test_exact_grid_against_corner_oracle(self):
        centers = tuple(map(F, (-2, 0, 2)))
        radii = (F(0), F(1, 2), F(2))
        slopes = (F(-3), F(-1, 2), F(0), F(1, 2), F(3))
        for args in product(centers, centers, radii, radii, radii, slopes):
            self.assertEqual(compatible(*args), corner_compatible(*args), args)

    def test_zero_radii_recovers_original_model(self):
        for beta in map(F, (-5, -4, -3, -2, -1, 0, 1)):
            self.assertEqual(compatible(F(1), F(-2), F(0), F(0), F(1), beta),
                             F(-3) <= beta <= F(-1))

    def test_disconnected_weak_first_stage(self):
        for beta in (F(-3), F(-2), F(-1), F(0), F(1), F(2), F(3)):
            self.assertEqual(compatible(F(0), F(-2), F(1), F(0), F(0), beta),
                             abs(beta) >= 2)

    def test_zero_slope_independent_of_first_stage(self):
        for p_hat, ep in product(map(F, (-2, 0, 2)), map(F, (0, 1, 2))):
            self.assertFalse(compatible(p_hat, F(-2), ep, F(1), F(0), F(0)))
            self.assertTrue(compatible(p_hat, F(-2), ep, F(1), F(1), F(0)))

    def test_instrument_relabeling(self):
        for beta in (F(-2), F(0), F(2)):
            args = (F(1), F(-2), F(1, 2), F(1, 4), F(1, 2), beta)
            self.assertEqual(compatible(*args),
                             compatible(-args[0], -args[1], *args[2:]))


if __name__ == '__main__':
    unittest.main()
