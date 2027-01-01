/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.DeductibleSeverity
import Mathlib.Tactic.NormNum

/-! # Deductible activation controls -/

public section

open MathEconLib.Probability

namespace MathEconLibTest.DeductibleSeverity

private def severity (i : Fin 2) : ℝ := if i = 0 then 2 else 4

private noncomputable def law : FinDist (Fin 2) := FinDist.uniform

private theorem severity_nonneg (i : Fin 2) : 0 ≤ severity i := by
  by_cases h : i = 0
  · norm_num [severity, h]
  · norm_num [severity, h]

/-- The lower gain activates only the second claim; the higher gain activates both. -/
theorem activation_increment :
    law.expectedDeductibleClaim severity 3 2 -
      law.expectedDeductibleClaim severity 3 1 = 5 / 2 := by
  norm_num [FinDist.expectedDeductibleClaim, FinDist.expect_eq_sum, law,
    FinDist.uniform_pmf, Fin.sum_univ_two, severity, smul_eq_mul, max_def]

/-- Holding the original active set fixed yields only two units, a strict
underestimate of the true increment. -/
theorem frozen_active_understates :
    law.expect (fun i ↦ if 3 < severity i then severity i else 0) <
      law.expectedDeductibleClaim severity 3 2 - law.expectedDeductibleClaim severity 3 1 := by
  rw [activation_increment]
  norm_num [FinDist.expect_eq_sum, law, FinDist.uniform_pmf, Fin.sum_univ_two,
    severity, smul_eq_mul]

/-- The exact least upper bound for the native finite law is five halves. -/
theorem premium_exact {W : ℝ} :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 → b - a ≤ 1 →
      law.expectedDeductibleClaim severity 3 b -
        law.expectedDeductibleClaim severity 3 a ≤ W) ↔ 5 / 2 ≤ W := by
  rw [law.expectedDeductibleClaim_premium_iff severity 3 severity_nonneg
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)]
  have h : max (0 : ℝ) (2 - 1) = 1 := by norm_num [max_def]
  rw [h, activation_increment]

end MathEconLibTest.DeductibleSeverity
