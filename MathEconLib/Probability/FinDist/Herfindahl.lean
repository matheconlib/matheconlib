/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Ring

/-!
# Concentration of a finite distribution

The Herfindahl index uses shares summing to one. It is the chance that two independent
draws select the same unit. For example, drawing two jobs with replacement selects the
same plant with probability equal to the Herfindahl index of plant employment shares.

The minimum for a fixed list of units is the reciprocal of the list size. Only
uniform weights attain it. Merging units weakly increases concentration, since two
draws that already coincide still coincide after the merger. A point mass attains
the maximum of one. On the percentage scale, multiply the index by 10,000.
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

/-- The maximum occurs precisely for a point mass. -/
theorem herfindahl_eq_one_iff [DecidableEq ι] :
    d.herfindahl = 1 ↔ ∃ i, d = pure i := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := d.exists_pmf_pos
    refine ⟨i, eq_pure_of_pmf_eq_one (le_antisymm (d.pmf_le_one i) ?_)⟩
    exact le_of_not_gt fun h ↦ he.not_lt (d.herfindahl_lt_one_iff.mpr ⟨i, hi, h⟩)
  · rintro ⟨i, rfl⟩
    simp [herfindahl]

/-- The Herfindahl index of the uniform distribution on n units is 1/n. -/
theorem herfindahl_uniform [Nonempty ι] :
    (uniform (α := ι)).herfindahl = (Fintype.card ι : ℝ)⁻¹ := by
  have h (i : ι) : (uniform (α := ι)) i ^ 2 =
      uniform i * (Fintype.card ι : ℝ)⁻¹ := by rw [sq, uniform_apply]
  simp_rw [herfindahl, h, ← Finset.sum_mul]
  rw [show ∑ i : ι, uniform i = 1 from uniform.sum_one, one_mul]

/-- Excess concentration above the equal-share benchmark is squared distance from it. -/
theorem herfindahl_sub_inv_card [Nonempty ι] :
    d.herfindahl - (Fintype.card ι : ℝ)⁻¹ = ∑ i, (d i - uniform i) ^ 2 := by
  have h (i : ι) : (d i - uniform i) ^ 2 =
      d i ^ 2 - 2 * d i * (Fintype.card ι : ℝ)⁻¹ + uniform i ^ 2 := by
    rw [uniform_apply]
    ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [show ∑ i, d i = 1 from d.sum_one, ← herfindahl, ← herfindahl, herfindahl_uniform]
  ring

/-- Sharp lower bound, including units with zero weight in the count. -/
theorem inv_card_le_herfindahl : (Fintype.card ι : ℝ)⁻¹ ≤ d.herfindahl := by
  have : Nonempty ι := d.exists_pmf_pos.nonempty
  rw [← sub_nonneg, d.herfindahl_sub_inv_card]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equality at the lower bound forces equal shares. -/
theorem herfindahl_eq_inv_card_iff [Nonempty ι] :
    d.herfindahl = (Fintype.card ι : ℝ)⁻¹ ↔ d = uniform := by
  refine ⟨fun h ↦ ?_, fun he ↦ he.symm ▸ herfindahl_uniform⟩
  have hz := d.herfindahl_sub_inv_card
  rw [h, sub_self, eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hz
  exact FinDist.ext _ _ fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- After grouping units by f, two draws coincide when they have the same label. -/
theorem herfindahl_map (f : ι → κ) :
    (d.map f).herfindahl =
      d.expect (fun i ↦ d.expect fun j ↦ if f i = f j then (1 : ℝ) else 0) := by
  rw [← expect_same, expect_map]
  simp only [Function.comp_def, expect_map]

/-- Aggregation, for example from plants to firms, weakly raises concentration. -/
theorem herfindahl_le_map (f : ι → κ) : d.herfindahl ≤ (d.map f).herfindahl := by
  classical
  rw [d.herfindahl_map, ← d.expect_same]
  refine d.expect_mono _ _ fun i ↦ d.expect_mono _ _ fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  simp only [ite_eq_right h]
  split <;> simp

end MathEconLib.Probability.FinDist
