/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Fractional availability through the public examples import -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.Decision.BackupLoss

noncomputable section

private def shifts : FinDist (Bool × Bool) :=
  ⟨fun _ ↦ 1 / 4, by
    constructor
    · intro i
      norm_num
    · norm_num [Fintype.sum_prod_type, Fintype.sum_bool]⟩

private theorem shifts_apply (x : Bool × Bool) : shifts x = 1 / 4 := rfl

private def loss (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then 300 else 100) else 0

private theorem low : shifts.bottomMass loss (3 / 8) = 0 := by
  rw [shifts.bottomMass_cutoff_eq loss (t := 0)]
  · norm_num [FinDist.expect, FinDist.pmf_eq_coe, Fintype.sum_prod_type,
      Fintype.sum_bool, shifts_apply, loss, smul_eq_mul, max_def]
  all_goals
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, shifts_apply, loss]

private theorem high : shifts.bottomMass loss (1 - 3 / 8) = 25 / 2 := by
  rw [shifts.bottomMass_cutoff_eq loss (t := 100)]
  · norm_num [FinDist.expect, FinDist.pmf_eq_coe, Fintype.sum_prod_type,
      Fintype.sum_bool, shifts_apply, loss, smul_eq_mul, max_def]
  all_goals
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, shifts_apply, loss]

example (y : ℝ) :
    (∃ j, Available shifts (3 / 8) j ∧ savings loss j = y) ↔ y ∈ Set.Icc 0 (175 / 2) := by
  rw [exists_available_law_iff shifts loss (a := 3 / 8) (by norm_num [Set.mem_Icc]),
    low, high]
  have he : shifts.expect loss = 100 := by
    norm_num [FinDist.expect, FinDist.pmf_eq_coe, Fintype.sum_prod_type, Fintype.sum_bool,
      shifts_apply, loss, smul_eq_mul]
  rw [he]
  norm_num

example {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j, Available d a j ∧ savings X j = a * d.expect X := by
  rw [exists_available_law_iff d X ha]
  refine ⟨d.bottomMass_le_mul_expect X ha, ?_⟩
  have hc : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  linarith [d.bottomMass_le_mul_expect X hc]

example (y : ℝ) : (∃ j, Available shifts 0 j ∧ savings loss j = y) ↔ y = 0 := by
  rw [exists_available_law_iff shifts loss (a := 0) (by norm_num [Set.mem_Icc])]
  simp [FinDist.bottomMass_one, Set.Icc_self]

example (y : ℝ) :
    (∃ j, Available shifts 1 j ∧ savings loss j = y) ↔ y = shifts.expect loss := by
  rw [exists_available_law_iff shifts loss (a := 1) (by norm_num [Set.mem_Icc])]
  simp [FinDist.bottomMass_one, Set.Icc_self]
