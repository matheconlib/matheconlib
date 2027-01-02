/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.DiDSensitivity
import MathEconLibExamples.Econometrics.StaggeredDiD.StudyInference
import Mathlib.Tactic.NormNum

/-! # Regression error on a control-only stratum and an empty stratum -/

set_option linter.privateModule false

open MathEconLib.Probability Set
open MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment

namespace MathEconLibTest.Econometrics.DiDSensitivity

noncomputable section

private def p : FinDist (Fin 3) := FinDist.pure 0
private def q : FinDist (Fin 3) :=
  ⟨![1 / 2, 1 / 2, 0], by constructor <;> norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ]⟩

private lemma q_apply (x : Fin 3) : q x = ![(1 : ℝ) / 2, 1 / 2, 0] x := rfl

-- The regression is exact on target support, but a control-only stratum contributes −1/2.
example :
    (∀ x, 0 < p x → (![0, 1, 0] : Fin 3 → ℝ) x = 0) ∧
      remainder p q ![0, 1, 0] 0 1 = -1 / 2 := by
  constructor
  · intro x
    fin_cases x <;> norm_num [p]
  · norm_num [remainder, p, q_apply, Fin.sum_univ_succ]

-- The first and third coordinates balance. No error bound is needed there.
example : |remainder p q ![20, 1, 100] 0 ![2, 1, 0]| ≤ 1 / 2 := by
  refine (abs_remainder_le_of_imbalance p q _ _ _ ![0, 1, 0] ?_).trans ?_
  · intro x
    fin_cases x <;> norm_num [p, q_apply]
  · norm_num [p, q_apply, Fin.sum_univ_succ]

-- Neither nuisance is controlled at the empty stratum.
example : |remainder p q ![0, 1, 100] 0 ![2, 1, 100]| ≤ 1 * 1 := by
  apply abs_remainder_le_of_support
  · intro x
    fin_cases x <;> norm_num [p, q_apply]
  · norm_num
  · intro x
    fin_cases x <;> norm_num [ratio, p, q_apply]
  · intro x
    fin_cases x <;> norm_num [q_apply]

-- The first and last errors are fixed. A positive error in the second stratum
-- gives a negative remainder, and every value in the interval is attained.
example (b : Fin 3 → ℝ) :
    (fun r ↦ remainder p q b r 1) '' {r | b - r ∈ Icc ![0, 1, 0] ![0, 3, 0]} =
      Icc (-3 / 2) (-1 / 2) := by
  rw [image_remainder_of_le]
  · norm_num [p, q_apply, Fin.sum_univ_succ, min_def, max_def]
  · intro x
    fin_cases x <;> norm_num

example (b : Fin 3 → ℝ) :
    (fun r ↦ remainder p q b r 1) '' {r | b - r ∈ Icc (-![0, 1, 0]) ![0, 1, 0]} =
      Icc (-1 / 2) (1 / 2) := by
  rw [image_remainder]
  · norm_num [p, q_apply, Fin.sum_univ_succ]
  · intro x
    fin_cases x <;> norm_num

-- On a target-only stratum no choice of weights substitutes for extrapolation.
example (b ρ : Fin 3 → ℝ) :
    ¬ ∀ r, EqOn r b {1} → remainder p (FinDist.pure 1) b r ρ = 0 := by
  rw [remainder_zero_forall_iff]
  intro h
  simpa [p] using h 0 (by simp)

open MathEconLib.Examples.Econometrics.StaggeredDiD MeasureTheory
open scoped NNReal

-- With exact balance, the bias allowance vanishes without any regression bounds.
example {Ω K X Ξ : Type*} [Fintype Ω] [Fintype K] [Fintype X] [Fintype Ξ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {D : Panel Ω} {S : Study D K X}
    (P : S.Draw Ξ) (r ρ : K → X → ℝ) {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, (S.cell k).Valid (S.cov k))
    (balanced : ∀ k s, Strata.marginal (S.cell k).controls (S.cov k) s * ρ k s =
      Strata.marginal (S.cell k).target (S.cov k) s)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Icc (Weighted.average S.weights (P.contribution r ρ) N z - R)
        (Weighted.average S.weights (P.contribution r ρ) N z + R)} := by
  simpa only [mul_zero, Finset.sum_const_zero, FinDist.expect_const, add_zero] using
    P.coverage_of_imbalance r ρ hN L U valid (fun _ _ ↦ 0)
      (fun k s h ↦ (h (balanced k s)).elim) bounded hα hα'

end

end MathEconLibTest.Econometrics.DiDSensitivity
