/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.Probability.FinDist.Poisson
import Mathlib.Tactic.Linarith

/-!
# Tests for the stationary mean criterion

The flip chain has period two. Two absorbing jobs may agree on long-run pay
despite different earnings in training. Unequal absorbing wages rule out any gain.
-/

open MathEconLib.Probability FinDist

-- Alternating jobs have the same long-run average for every initial phase.
example (w : Bool → ℝ) :
    ∃ v : Bool → ℝ, ∀ i, w i + ((FinDist.pure (!i)).expect v - v i) =
      (w false + w true) / 2 := by
  apply (exists_poisson_iff (fun i ↦ FinDist.pure (!i)) w _).mpr
  intro μ hμ
  have h : μ.expect (fun i ↦ (FinDist.pure (!i)).expect w) - μ.expect w = 0 := by
    rw [← expect_finMixture, hμ, sub_self]
  simp only [expect_pure] at h
  have he : w + (fun i ↦ w (!i)) = fun _ ↦ w false + w true := by
    funext i
    cases i <;> simp [add_comm]
  have ha := congrArg μ.expect he
  rw [expect_add, expect_const] at ha
  linarith only [h, ha]

-- Training lasts one period. Either permanent job pays the same wage.
example (bonus wage : ℝ) :
    let P : Option Bool → FinDist (Option Bool) := fun s ↦ FinDist.pure (some (s.getD false))
    let r : Option Bool → ℝ := fun s ↦ if s = none then bonus else wage
    ∃ v : Option Bool → ℝ, ∀ i, r i + ((P i).expect v - v i) = wage := by
  intro P r
  apply (exists_poisson_iff P r wage).mpr
  intro μ hμ
  have hr : (fun i ↦ (P i).expect r) = fun _ ↦ wage := by
    funext i
    simp [P, expect_pure, r]
  calc
    μ.expect r = (finMixture μ P).expect r := by rw [hμ]
    _ = wage := by rw [expect_finMixture, hr, expect_const]

-- A single stationary law would give a false positive here.
example (w : Bool → ℝ) (hw : w false ≠ w true) :
    ¬ ∃ (g : ℝ) (v : Bool → ℝ), ∀ i, w i + ((FinDist.pure i).expect v - v i) = g := by
  rintro ⟨g, v, hv⟩
  have h := (exists_poisson_iff FinDist.pure w g).mp ⟨v, hv⟩
  have he (i : Bool) := h (FinDist.pure i) (finMixture_pure_right _)
  apply hw
  simpa only [expect_pure] using (he false).trans (he true).symm
