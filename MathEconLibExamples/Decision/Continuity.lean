/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib.Decision.Continuity
import Mathlib.Tactic.NormNum

/-!
# Mixture continuity: worked examples
-/

-- This module only contains anonymous examples.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.Preferences

/-- Indifference between all lotteries is continuous in mixtures. -/
example : IsMixtureContinuous (Preference.ofUtility fun _ : FinDist (Fin 3) => (0 : ℕ)) :=
  isMixtureContinuousOn_of_not_exists fun ⟨_, _, _, _, _, _, h, _⟩ =>
    lt_irrefl 0 ((Preference.ofUtility_lt_iff _ _ _).1 h)

/-- A preference with `[2] ≺ [1] ≺ [0]` that is not continuous in mixtures on degenerate
lotteries. -/
example (u : FinDist (Fin 3) → ℝ) (hu0 : u (FinDist.pure 0) = 2) (hu1 : u (FinDist.pure 1) = 1)
    (hu : ∀ p, p ≠ FinDist.pure 0 → p ≠ FinDist.pure 1 → u p = 0) :
    ¬ IsMixtureContinuousOn degenerate (Preference.ofUtility u) := by
  intro h
  have hne : ∀ {i j : Fin 3}, i ≠ j → FinDist.pure i ≠ (FinDist.pure j : FinDist (Fin 3)) :=
    fun {i j} hij he => by
      have := congrArg (fun d : FinDist (Fin 3) => d.pmf i) he
      simp [Ne.symm hij] at this
  have hu2 : u (FinDist.pure 2) = 0 := hu _ (hne (by decide)) (hne (by decide))
  obtain ⟨α, -, hα1, hind⟩ := h _ (pure_mem_degenerate 0) _ (pure_mem_degenerate 1) _
    (pure_mem_degenerate 2)
    ((Preference.ofUtility_lt_iff _ _ _).2 (by rw [hu0, hu1]; norm_num))
    ((Preference.ofUtility_lt_iff _ _ _).2 (by rw [hu1, hu2]; norm_num))
  have hm0 : FinDist.mixture α (FinDist.pure 0) (FinDist.pure 2) ≠
      (FinDist.pure 0 : FinDist (Fin 3)) := fun he => by
    have h0 := congrArg (fun p : FinDist (Fin 3) => p.pmf 0) he
    simp only [FinDist.mixture_pmf, FinDist.pure_pmf] at h0
    norm_num at h0
    rw [h0] at hα1
    exact lt_irrefl _ hα1
  have hm1 : FinDist.mixture α (FinDist.pure 0) (FinDist.pure 2) ≠
      (FinDist.pure 1 : FinDist (Fin 3)) := fun he => by
    have h1 := congrArg (fun p : FinDist (Fin 3) => p.pmf 1) he
    simp only [FinDist.mixture_pmf, FinDist.pure_pmf] at h1
    norm_num at h1
  have := (Preference.ofUtility_antisymmRel_iff u _ _).1 hind
  rw [hu1, hu _ hm0 hm1] at this
  norm_num at this
