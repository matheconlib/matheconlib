/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

/-!
# A finite capacity threshold search for maximum production

Capacity additions are divisible and have constant nonnegative prices.
A candidate includes every stage at or below one installed capacity.
Equal capacities enter together. No enumeration of arbitrary subsets is needed.
-/

@[expose] public section

namespace MathEconLibExamples.CapacityPrefix

variable {I : Type*} [Fintype I]

/-- The stages through the capacity of stage j, including all ties. -/
noncomputable def stages (c : I → ℝ) (j : I) : Finset I :=
  Finset.univ.filter fun i ↦ c i ≤ c j

/-- Stages indexing candidate bounds with positive denominator. -/
noncomputable def candidates (c p : I → ℝ) : Finset I :=
  Finset.univ.filter fun j ↦ 0 < ∑ i ∈ stages c j, p i

/-- Output supported by spending B on the indicated group. -/
noncomputable def output (c p : I → ℝ) (B : ℝ) (j : I) : ℝ :=
  (B + ∑ i ∈ stages c j, p i * c i) / ∑ i ∈ stages c j, p i

/-- Investment required to reach a common rate. -/
noncomputable def cost (c p : I → ℝ) (q : ℝ) : ℝ :=
  ∑ i, p i * max 0 (q - c i)

variable {c p : I → ℝ} {B q : ℝ}

theorem nonempty (c : I → ℝ) (ht : 0 < ∑ i, p i) : (candidates c p).Nonempty := by
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at ht
    exact lt_irrefl _ ht
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image _ c hn
  have he : stages c j = Finset.univ := by
    ext i
    simp [stages, hm i (Finset.mem_univ i)]
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [he]; exact ht⟩⟩

/-- Testing at most one bound per stage decides affordability. -/
theorem affordable_iff (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B) :
    cost c p q ≤ B ↔ ∀ j ∈ candidates c p, q ≤ output c p B j := by
  have lin (s : Finset I) :
      ∑ i ∈ s, p i * (q - c i) = q * (∑ i ∈ s, p i) - ∑ i ∈ s, p i * c i := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_comm q]
  constructor
  · intro h j hj
    rw [output, le_div_iff₀ (Finset.mem_filter.mp hj).2, ← sub_le_iff_le_add, ← lin]
    refine le_trans (Finset.sum_le_sum (s := stages c j) (fun i _ ↦
      mul_le_mul_of_nonneg_left (le_max_right 0 (q - c i)) (hp i))) ?_
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ mul_nonneg (hp i) (le_max_left _ _)) h
  · intro h
    let s := Finset.univ.filter fun i ↦ c i < q
    have he : cost c p q = ∑ i ∈ s, p i * (q - c i) := by
      unfold cost s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with k
      · rw [max_eq_right (sub_nonneg.mpr k.le)]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt k)), mul_zero]
    rw [he]
    by_cases hn : s.Nonempty
    · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s c hn
      have hk : stages c j = s := by
        ext i
        exact ⟨fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2⟩,
          fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm i hi⟩⟩
      rw [lin, sub_le_iff_le_add]
      rcases lt_or_ge 0 (∑ i ∈ s, p i) with hpos | hz
      · rw [← hk] at hpos ⊢
        exact (le_div_iff₀ hpos).mp (h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
      · have hq : 0 ≤ q := (hc j).trans (Finset.mem_filter.mp hj).2.le
        exact (mul_nonpos_of_nonneg_of_nonpos hq hz).trans
          (add_nonneg hB (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hc i)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      exact hB

/-- The minimum candidate is feasible and dominates every affordable output. -/
theorem greatest (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B)
    (ht : 0 < ∑ i, p i) :
    ∃ j ∈ candidates c p, IsGreatest {r | 0 ≤ r ∧ cost c p r ≤ B} (output c p B j) := by
  obtain ⟨j, hj, h⟩ := Finset.exists_min_image _ (output c p B) (nonempty c ht)
  refine ⟨j, hj, ⟨?_, (affordable_iff hc hp hB).mpr h⟩, ?_⟩
  · exact div_nonneg (add_nonneg hB (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hp i) (hc i))) (Finset.mem_filter.mp hj).2.le
  · exact fun _ hr ↦ (affordable_iff hc hp hB).mp hr.2 j hj

end MathEconLibExamples.CapacityPrefix
