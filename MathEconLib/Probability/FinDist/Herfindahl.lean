/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Concentration of a finite distribution

The Herfindahl index uses shares summing to one. It is the chance that two independent
draws select the same unit. For example, drawing two jobs with replacement selects the
same plant with probability equal to the Herfindahl index of plant employment shares.

The minimum for a fixed list of units is the reciprocal of the list size. Only
uniform weights attain it. Merging units weakly increases concentration, since two
draws that already coincide still coincide after the merger. A point mass attains
the maximum of one. Every value between the bounds is attainable. Conversely, given
group shares, the attainable indices before grouping are exactly the positive values
up to the grouped index if we can vary the number of underlying units.

On the percentage scale, multiply the index by 10,000.
-/

@[expose] public section

open Set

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

/-- The weights sum to one, so the collision probability is positive. -/
theorem herfindahl_pos : 0 < d.herfindahl := by
  have : Nonempty ι := d.exists_pmf_pos.nonempty
  exact lt_of_lt_of_le (by positivity) d.inv_card_le_herfindahl

/-- Every index between the uniform and point-mass bounds is attained. -/
theorem exists_herfindahl_eq_iff {A : Type*} [Fintype A] [Nonempty A] (h : ℝ) :
    (∃ d : FinDist A, d.herfindahl = h) ↔ h ∈ Icc (Fintype.card A : ℝ)⁻¹ 1 := by
  classical
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.inv_card_le_herfindahl, d.herfindahl_le_one⟩
  intro hh
  let a := Classical.arbitrary A
  let u : FinDist A := FinDist.uniform
  let p := FinDist.pure a
  let F := fun t : ℝ ↦ ∑ i, (t * p i + (1 - t) * u i) ^ 2
  have hc : Continuous F := by
    unfold F
    fun_prop
  have h0 : F 0 = (Fintype.card A : ℝ)⁻¹ := by
    simpa only [F, zero_mul, zero_add, sub_zero, one_mul, FinDist.herfindahl] using
      (FinDist.herfindahl_uniform (ι := A))
  have h1 : F 1 = 1 := by
    simpa only [F, one_mul, sub_self, zero_mul, add_zero, FinDist.herfindahl] using
      (p.herfindahl_eq_one_iff.mpr ⟨a, rfl⟩)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
    hc.continuousOn (show h ∈ Icc (F 0) (F 1) by rwa [h0, h1])
  exact ⟨FinDist.mixture ⟨t, ht⟩ p u, he⟩

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A]

/-- Use the same internal distribution of shares within each observed group. -/
private noncomputable def splitShares (y : FinDist R) (d : FinDist A) : FinDist (R × A) :=
  ⟨fun x ↦ y x.1 * d x.2, fun x ↦ mul_nonneg (y.nonneg _) (d.nonneg _), by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, show ∑ a, d a = 1 from d.sum_one, mul_one]
    exact y.sum_one⟩

omit [DecidableEq R] in
private lemma splitShares_apply (y : FinDist R) (d : FinDist A) (x : R × A) :
    splitShares y d x = y x.1 * d x.2 := rfl

private lemma map_splitShares (y : FinDist R) (d : FinDist A) :
    (splitShares y d).map Prod.fst = y := by
  apply FinDist.ext
  intro i
  rw [FinDist.pmf_eq_coe, FinDist.pmf_eq_coe, FinDist.map_apply, Finset.sum_filter,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [splitShares_apply, ← Finset.mul_sum, show ∑ a, d a = 1 from d.sum_one]

omit [DecidableEq R] in
private lemma herfindahl_splitShares (y : FinDist R) (d : FinDist A) :
    (splitShares y d).herfindahl = y.herfindahl * d.herfindahl := by
  simp only [FinDist.herfindahl, Fintype.sum_prod_type, splitShares_apply, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- The exact feasible domain for a disaggregated HHI. The construction uses
a common finite number of slots per group and allows zero weights.
A prescribed number of units can impose further constraints. -/
theorem exists_map_herfindahl_iff (y : FinDist R) (h : ℝ) :
    (∃ (n : ℕ) (z : FinDist (R × Fin (n + 1))),
      z.map Prod.fst = y ∧ z.herfindahl = h) ↔ 0 < h ∧ h ≤ y.herfindahl := by
  constructor
  · rintro ⟨n, z, rfl, rfl⟩
    exact ⟨z.herfindahl_pos, z.herfindahl_le_map Prod.fst⟩
  rintro ⟨hh, hu⟩
  have hy := hh.trans_le hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hh hy)
  obtain ⟨d, hd⟩ := (exists_herfindahl_eq_iff (A := Fin (n + 1)) (h / y.herfindahl)).mpr
    ⟨by simpa [one_div] using hn.le, (div_le_one hy).mpr hu⟩
  refine ⟨n, splitShares y d, map_splitShares y d, ?_⟩
  rw [herfindahl_splitShares, hd, mul_div_cancel₀ _ hy.ne']

end MathEconLib.Probability.FinDist
