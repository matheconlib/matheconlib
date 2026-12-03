"""Regression tests for the numerical illustration, not Lean proof checks."""

import random
import unittest

from bounded_exclusion_bootstrap import bootstrap_contrasts, contrasts, endpoints, ols_slope


class BoundedExclusionTests(unittest.TestCase):
    def test_issue_311_sample(self):
        rows = [(0, 1, 5), (0, 3, 1), (1, 2, 2), (1, 4, 0)]
        self.assertEqual(contrasts(rows), (1, -2))
        for delta, expected in [(0, (-2, -2)), (1, (-3, -1)), (2, (-4, 0))]:
            with self.subTest(delta=delta):
                self.assertEqual(endpoints(1, -2, delta), expected)
                self.assertEqual(endpoints(-1, 2, delta), expected)

    def test_missing_group(self):
        self.assertIsNone(contrasts([(0, 1, 2), (0, 2, 3)]))

    def test_invalid_intervals(self):
        for args in [(0, 0, 1), (0, 2, 1), (1, 2, -1), (1, float('nan'), 1)]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                endpoints(*args)

    def test_small_nonzero_first_stage_is_not_discarded(self):
        self.assertEqual(endpoints(1e-9, 0, 1), (-1 / 1e-9, 1 / 1e-9))

    def test_bootstrap_is_reproducible(self):
        rows = [(0, 0, 1), (1, 1, -1)]
        first = bootstrap_contrasts(rows, 20, random.Random(311))
        second = bootstrap_contrasts(rows, 20, random.Random(311))
        self.assertEqual(first, second)
        draws, missing, zero = first
        self.assertEqual(draws, [(1, -2)] * 20)
        self.assertGreater(missing, 0)
        self.assertEqual(zero, 0)

    def test_retry_limit_for_missing_groups(self):
        with self.assertRaisesRegex(ValueError, '0 accepted, 4 missing-group, 0 zero'):
            bootstrap_contrasts([(0, 0, 1), (0, 1, 2)], 2, random.Random(1), 4)

    def test_retry_limit_for_zero_first_stage(self):
        class Alternating:
            index = 0

            def randrange(self, n):
                self.index = 1 - self.index
                return self.index

        with self.assertRaisesRegex(ValueError, '0 accepted, 0 missing-group, 4 zero'):
            bootstrap_contrasts([(0, 1, 1), (1, 1, 2)], 2, Alternating(), 4)

    def test_invalid_sample_sizes(self):
        for rows, reps in [([], 2), ([(0, 0, 0), (1, 1, 1)], 1)]:
            with self.assertRaises(ValueError):
                bootstrap_contrasts(rows, reps, random.Random(0))

    def test_ols_constant_price(self):
        with self.assertRaises(ValueError):
            ols_slope([(0, 1, 2), (1, 1, 3)])


if __name__ == '__main__':
    unittest.main()
