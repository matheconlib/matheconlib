/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public signatures and the exact grant for a two-outcome investment. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.DynamicProgramming.InvestmentThreshold NNReal

noncomputable section

example {β : ℝ≥0} (hβ : β < 1) (m : ℝ) {W : ℝ → ℝ} (hW : LipschitzWith β W) :
    IsLeast {s : ℝ | 0 ≤ s ∧ max 0 (W s) ≤ m + s} (grant hβ m hW) :=
  isLeast_grant hβ m hW

example {I J : Type*} [Fintype I] [Fintype J] (p : FinDist I) (x : I → ℝ)
    (q : FinDist J) (y : J → ℝ) (β : ℝ≥0) (hβ : 0 < β) (c : ℝ)
    (he : p.expect x = q.expect y) :
    (∀ s, wait p x β c s ≤ wait q y β c s) ↔ q.IncreasingConcaveLE y p x :=
  wait_le_iff_order p x β c q y hβ he

private def project (i : Bool) : ℝ := if i then 4 else -2

private def forecast := wait FinDist.uniform project (3/4) 0

private theorem responsive : LipschitzWith (3/4) forecast :=
  wait_lipschitz _ _ _ _

private theorem mean_one : FinDist.uniform.expect project = 1 := by
  norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, project]

-- Without a grant, the review option is worth 3/2 against immediate value 1.
example : max 0 (FinDist.uniform.expect project + 0) < forecast 0 := by
  rw [mean_one]
  norm_num [forecast, wait, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, project]

-- A fee of exactly 1/2 exhausts the gain from delaying.
example (c : ℝ) : 1 < wait FinDist.uniform project (3/4) c 0 ↔ c < 1/2 := by
  norm_num [wait, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, project]
  constructor <;> intro h <;> linarith

private theorem tie : 1 + (4:ℝ)/5 = forecast (4/5) := by
  norm_num [forecast, wait, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, project]

example : grant (by norm_num : (3/4 : ℝ≥0) < 1) (FinDist.uniform.expect project) responsive =
    4/5 := by
  rw [mean_one]
  have h : cutoff (by norm_num : (3/4 : ℝ≥0) < 1) 1 responsive = 4/5 := by
    apply le_antisymm
    · exact (install_vs_wait_iff _ _ _ _).mp tie.ge
    · exact not_lt.mp (fun hlt ↦ tie.le.not_gt ((strict_install_iff _ _ _ _).mpr hlt))
  rw [grant, h]
  norm_num

-- The same mean, with no information arriving, requires no subsidy.
example : grant (by norm_num : (3/4 : ℝ≥0) < 1) 1
    (wait_lipschitz (FinDist.pure ()) (fun _ ↦ 1) (3/4) 0) = 0 := by
  apply le_antisymm
  · rw [grant_le_iff]
    norm_num [wait, FinDist.expect_pure]
  · exact le_max_left _ _

-- A null cell need not be assigned a meaningful conditional mean.
example : ((FinDist.pure false).finMixture (fun _ ↦ FinDist.uniform)).IncreasingConcaveLE
    project (FinDist.pure false) (fun i ↦ if i then 42 else 1) := by
  apply refinement_order
  intro i hi
  cases i
  · exact mean_one.symm
  · simp [FinDist.support] at hi

end
