/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# Concentration of a finite distribution

The Herfindahl index uses shares summing to one. It is the chance that two independent
draws select the same unit. For example, drawing two jobs with replacement selects the
same plant with probability equal to the Herfindahl index of plant employment shares.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {ι : Type*} [Fintype ι] (d : FinDist ι)

/-- The Herfindahl index on the unit scale. -/
noncomputable def herfindahl : ℝ := ∑ i, d i ^ 2

/-- Collision probability under two independent draws. -/
theorem expect_same [DecidableEq ι] :
    d.expect (fun i ↦ d.expect fun j ↦ if i = j then (1 : ℝ) else 0) = d.herfindahl := by
  simp [expect, herfindahl, sq]

/-- Total Bernoulli variance of the coordinate indicators. -/
theorem sum_mul_one_sub_eq_one_sub_herfindahl :
    ∑ i, d i * (1 - d i) = 1 - d.herfindahl := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, herfindahl, sq]
  rw [show ∑ i, d i = 1 from d.sum_one]

/-- Concentration never exceeds one. -/
theorem herfindahl_le_one : d.herfindahl ≤ 1 := by
  rw [← sub_nonneg, ← sum_mul_one_sub_eq_one_sub_herfindahl]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (d.nonneg i) (sub_nonneg.mpr (d.pmf_le_one i))

/-- An index has a positive dispersion factor precisely when some share lies strictly
between zero and one. Zero-weight units may be included. -/
theorem herfindahl_lt_one_iff :
    d.herfindahl < 1 ↔ ∃ i, 0 < d i ∧ d i < 1 := by
  rw [← sub_pos, ← sum_mul_one_sub_eq_one_sub_herfindahl,
    Finset.sum_pos_iff_of_nonneg (f := fun i ↦ d i * (1 - d i))
      (fun i _ ↦ mul_nonneg (d.nonneg i) (sub_nonneg.mpr (d.pmf_le_one i)))]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun i ↦ ⟨fun h ↦ ?_, fun h ↦ mul_pos h.1 (sub_pos.mpr h.2)⟩
  exact ⟨pos_of_mul_pos_left h (sub_nonneg.mpr (d.pmf_le_one i)),
    sub_pos.mp (pos_of_mul_pos_right h (d.nonneg i))⟩

end MathEconLib.Probability.FinDist
