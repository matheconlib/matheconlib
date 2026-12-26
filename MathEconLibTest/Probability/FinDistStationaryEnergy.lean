/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.Probability.FinDist.StationaryEnergy

/-!
# Tests for stationary energy

A one-way transition from a transient state need not preserve a function harmonic
on the stationary support. Two absorbing classes need not share a common value.
-/

open MathEconLib.Probability FinDist

-- All mass stays at false. The transition true → false changes the value.
example :
    let P : Bool → FinDist Bool := fun _ ↦ FinDist.pure false
    let μ := FinDist.pure false
    let v : Bool → ℝ := fun i ↦ if i then 1 else 0
    finMixture μ P = μ ∧ (∀ i, 0 < μ.pmf i → (P i).expect v = v i) ∧
      0 < (P true).pmf false ∧ v false ≠ v true := by
  intro P μ v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, μ]
  · intro i
    cases i <;> simp [P, μ, expect_pure]
  · simp [P]
  · simp [v]

-- A potential need not be unique up to a single additive constant.
example (v : Bool → ℝ) (h : v false ≠ v true) :
    (∀ i, (FinDist.pure i).expect v = v i) ∧ ¬ ∃ c, ∀ i, v i = c := by
  refine ⟨fun i ↦ expect_pure i v, ?_⟩
  rintro ⟨_, hc⟩
  exact h ((hc false).trans (hc true).symm)
