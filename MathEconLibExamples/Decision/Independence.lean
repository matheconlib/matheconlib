/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib.Decision.Independence
import Mathlib.Tactic.Linarith

/-!
# Mixture independence: worked examples
-/

-- This module only contains anonymous examples.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.Preferences

/-- Ranking lotteries by the probability of the prize `0` satisfies independence. -/
example : IsMixtureIndependent (Preference.ofUtility fun p : FinDist (Fin 2) => p.pmf 0) := by
  rw [isMixtureIndependent_iff]
  intro p q r α hα
  simp only [Preference.ofUtility_le_iff, FinDist.mixture_pmf]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

example (R : Preference (FinDist (Fin 2))) (hI : IsMixtureIndependentOn degenerate degenerate R)
    (h01 : FinDist.pure 1 ≺[R] FinDist.pure 0) :
    FinDist.mixture ⟨0.2, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1) ≺[R]
      FinDist.mixture ⟨0.7, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1) :=
  (hI.lt_mixture_iff h01 _ _).1 (by norm_num)

/-- Why `α = 0` is excluded. -/
example (p q r : FinDist (Fin 2)) : FinDist.mixture 0 p r = FinDist.mixture 0 q r := by simp
