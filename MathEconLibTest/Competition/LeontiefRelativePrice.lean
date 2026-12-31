/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefRelativePrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Positive inverse, charge-residual and homogeneous price-feedback controls -/

@[expose] public noncomputable section

open Matrix MathEconLib.BirkhoffHopf MathEconLibExamples.Leontief.RelativePrice

namespace MathEconLibTest.LeontiefRelativePrice

/-- Every sector uses a quarter unit of each intermediate input. -/
def mixingA : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 4

/-- The exact two-sector Leontief inverse. -/
def mixingL : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = j then 3 / 2 else 1 / 2

theorem mixing_right_inv : (1 - mixingA) * mixingL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mixingA, mixingL]

theorem mixing_left_inv : mixingL * (1 - mixingA) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mixingA, mixingL]

theorem mixing_isUnit : IsUnit (1 - mixingA) :=
  ⟨⟨1 - mixingA, mixingL, mixing_right_inv, mixing_left_inv⟩, rfl⟩

theorem mixing_inverse : (1 - mixingA)⁻¹ = mixingL :=
  Matrix.inv_eq_right_inv mixing_right_inv

theorem mixing_inverse_pos (i j : Fin 2) : 0 < ((1 - mixingA)⁻¹) i j := by
  rw [mixing_inverse, mixingL]
  split <;> norm_num

theorem mixing_cross_ratio : CrossRatioBound ((1 - mixingA)⁻¹)ᵀ 3 := by
  rw [mixing_inverse]
  intro j l i k
  fin_cases j <;> fin_cases l <;> fin_cases i <;> fin_cases k <;>
    norm_num [mixingL, Matrix.transpose_apply]

/-- Candidate prices (13/2, 7/2). -/
def candidate : Fin 2 → ℝ := fun i ↦ if i = 0 then 13 / 2 else 7 / 2

/-- Candidate primary charges (4,1). -/
def observedCharge : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1

theorem candidate_charge : impliedCharge mixingA candidate = observedCharge := by
  funext i
  fin_cases i <;> norm_num [impliedCharge, candidate, observedCharge, mixingA,
    Pi.sub_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

theorem candidate_charge_pos (i : Fin 2) : 0 < impliedCharge mixingA candidate i := by
  rw [candidate_charge]
  fin_cases i <;> norm_num [observedCharge]

theorem target_price : priceUpdate mixingA (fun _ ↦ 1) = fun _ ↦ 2 := by
  funext i
  rw [priceUpdate, mixing_inverse]
  fin_cases i <;> norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, mixingL]

/-- Real positive-charge certificate with the inverse-derived coefficient 1/2. -/
theorem example_relative_error :
    logPriceGap candidate (fun _ ↦ 2) ≤ (1 / 2 : ℝ) * logPriceGap observedCharge (fun _ ↦ 1) := by
  have h := logPriceGap_le_chargeResidual mixingA mixing_isUnit mixing_inverse_pos
    (q := 3) (by norm_num) mixing_cross_ratio candidate (fun _ ↦ 1)
    candidate_charge_pos (fun _ ↦ zero_lt_one)
  rw [target_price, candidate_charge] at h
  norm_num at h
  exact h

/-- A concrete normalized-coordinate certificate, with sector 1 as numeraire. -/
theorem example_numeraire_error :
    |Real.log (13 / 7 : ℝ)| ≤ (1 / 2 : ℝ) * logPriceGap observedCharge (fun _ ↦ 1) := by
  have h := normalized_logError_le_chargeResidual mixingA mixing_isUnit mixing_inverse_pos
    (q := 3) (by norm_num) mixing_cross_ratio candidate (fun _ ↦ 1)
    candidate_charge_pos (fun _ ↦ zero_lt_one) 1 0
  rw [target_price, candidate_charge] at h
  norm_num [normalizePrice, candidate] at h
  convert h using 1

/-- Positive candidate prices need not imply positive primary charges. -/
theorem negative_implied_charge :
    impliedCharge mixingA (fun i ↦ if i = 0 then 1 else 4) 0 = -1 / 4 := by
  norm_num [impliedCharge, mixingA, Pi.sub_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- No intermediate mixing leaves all relative prices unchanged. -/
theorem identity_update (c : Fin 2 → ℝ) : priceUpdate 0 c = c := by
  simp [priceUpdate]

theorem identity_no_cross_ratio (q : ℝ) :
    ¬ CrossRatioBound (1 : Matrix (Fin 2) (Fin 2) ℝ) q := by
  intro h
  have hh := h 0 1 0 1
  norm_num [Matrix.one_apply] at hh


/-- Positive intermediate feedback with diagonal one half and off-diagonal
one quarter. This differs from the constant-row inverse example. -/
def feedbackA : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = j then 1 / 2 else 1 / 4

theorem feedbackA_pos (i j : Fin 2) : 0 < feedbackA i j := by
  unfold feedbackA
  split <;> norm_num

theorem feedbackA_cross_ratio : CrossRatioBound feedbackAᵀ 2 := by
  intro j l i k
  fin_cases j <;> fin_cases l <;> fin_cases i <;> fin_cases k <;>
    norm_num [feedbackA, Matrix.transpose_apply]

/-- A supplied normalized positive reference; not an eigenvalue search. -/
theorem feedbackA_fixed : feedback feedbackA 1 (fun _ ↦ 1) = fun _ ↦ 1 := by
  funext i
  fin_cases i <;> norm_num [feedback, normalizePrice, feedbackA,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- Initial price ratio 1:3. -/
def initialPrice : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3

theorem initialPrice_pos (i : Fin 2) : 0 < initialPrice i := by
  fin_cases i <;> norm_num [initialPrice]

/-- Exact first step with numeraire in the second coordinate. -/
theorem feedback_first :
    priceOrbit feedbackA 1 initialPrice 1 = fun i ↦ if i = 0 then 5 / 7 else 1 := by
  funext i
  fin_cases i <;> norm_num [priceOrbit, feedback, normalizePrice, feedbackA, initialPrice,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- Exact second step, preserving numeraire and improving the relative price. -/
theorem feedback_second :
    priceOrbit feedbackA 1 initialPrice 2 = fun i ↦ if i = 0 then 17 / 19 else 1 := by
  change feedback feedbackA 1 (priceOrbit feedbackA 1 initialPrice 1) = _
  rw [feedback_first]
  funext i
  fin_cases i <;> norm_num [feedback, normalizePrice, feedbackA,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- The native geometric certificate covers every actual orbit horizon. -/
theorem feedback_geometric (n : ℕ) :
    logPriceGap (priceOrbit feedbackA 1 initialPrice n) (fun _ ↦ 1) ≤
      (1 / 3 : ℝ) ^ n * logPriceGap initialPrice (fun _ ↦ 1) := by
  have h := priceOrbit_error feedbackA feedbackA_pos 1 (q := 2) (by norm_num)
    feedbackA_cross_ratio initialPrice (fun _ ↦ 1) initialPrice_pos
    (fun _ ↦ zero_lt_one) feedbackA_fixed n
  norm_num at h
  exact h

/-- Identity feedback cannot force distinct normalized price ratios together. -/
theorem identity_feedback (p : Fin 2 → ℝ) (k : Fin 2) :
    feedback 1 k p = normalizePrice k p := by
  simp [feedback]

/-- A zero technology loses all price information, not a positive update. -/
theorem zero_feedback (p : Fin 2 → ℝ) (k : Fin 2) :
    feedback 0 k p = 0 := by
  funext i
  simp [feedback, normalizePrice]

end MathEconLibTest.LeontiefRelativePrice

end
