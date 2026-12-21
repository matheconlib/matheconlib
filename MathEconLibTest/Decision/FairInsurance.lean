/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public signatures for fair insurance

The wealth identities allow arbitrary losses and the mean identity allows real coverage.
Only the utility comparison takes a coverage fraction in the unit interval.
-/

-- This module contains only anonymous examples.
set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

variable {α : Type*} [Fintype α]

example (d : FinDist α) (L : α → ℝ) (w c : ℝ) :
    d.expect (fairInsuranceWealth d L w c) = w - d.expect L :=
  expect_fairInsuranceWealth d L w c

example (d : FinDist α) (L : α → ℝ) (w : ℝ) (a : α) :
    fairInsuranceWealth d L w 1 a = w - d.expect L :=
  fairInsuranceWealth_full d L w a

example (d : FinDist α) (L : α → ℝ) (w : ℝ)
    (c : unitInterval) {I : Set ℝ} {u : ℝ → ℝ} (hu : ConcaveOn ℝ I u)
    (hI : ∀ a, 0 < d.pmf a → fairInsuranceWealth d L w c a ∈ I) :
    d.expect (u ∘ fairInsuranceWealth d L w c) ≤
      d.expect (u ∘ fairInsuranceWealth d L w 1) :=
  expect_utility_le_fullInsurance d L w c hu hI
