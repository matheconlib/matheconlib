/-
Copyright (c) 2026 Bo Cowgill, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Weighted shortfalls and sharp thresholds

For nonnegative weights, the weighted sum of positive excesses above a level is
the greatest signed excess over all subsets. With a nonnegative allowance, only
subsets of positive weight constrain the level. When some weight is positive,
one such subset determines the least feasible level, which may be negative.

The active set can be computed by testing each observed level for feasibility.
It includes ties even when the allowance is zero.
-/

@[expose] public section

open Finset

namespace MathEconLib.WeightedShortfall

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (w z : ι → K) (B k : K)

/-- Total weighted excess of the observations above a common level. -/
def loss : K := ∑ i, w i * max (z i - k) 0

/-- The level at which a group's signed excess equals the allowance, provided
the group has positive weight. -/
def bound (s : Finset ι) : K := ((∑ i ∈ s, w i * z i) - B) / ∑ i ∈ s, w i

theorem loss_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ loss w z k :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_right _ _)

/-- A group may contain observations below the level. Its signed excess still
gives a lower bound on the total shortfall. -/
theorem sum_le_loss (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    ∑ i ∈ s, w i * (z i - k) ≤ loss w z k :=
  le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw i))
    (sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw i) (le_max_right _ _))

theorem loss_eq_sum_filter :
    loss w z k = ∑ i ∈ univ.filter (fun i ↦ k < z i), w i * (z i - k) := by
  rw [loss, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split
  · next h => rw [max_eq_left (sub_nonneg.mpr h.le)]
  · next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]

/-- Taking all strictly positive excesses attains the maximum over subsets. -/
theorem isGreatest_loss (hw : ∀ i, 0 ≤ w i) :
    IsGreatest (Set.range fun s : Finset ι ↦ ∑ i ∈ s, w i * (z i - k)) (loss w z k) := by
  refine ⟨⟨_, (loss_eq_sum_filter w z k).symm⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact sum_le_loss w z k hw s

omit [Fintype ι] in
theorem bound_le_iff {s : Finset ι} (hs : 0 < ∑ i ∈ s, w i) :
    bound w z B s ≤ k ↔ ∑ i ∈ s, w i * (z i - k) ≤ B := by
  simp_rw [mul_sub]
  rw [bound, div_le_iff₀ hs, mul_comm k, sum_sub_distrib, ← sum_mul, sub_le_comm]

omit [Fintype ι] [IsStrictOrderedRing K] in
theorem bound_eq_iff {s : Finset ι} (hs : 0 < ∑ i ∈ s, w i) :
    bound w z B s = k ↔ ∑ i ∈ s, w i * (z i - k) = B := by
  simp_rw [mul_sub]
  rw [bound, div_eq_iff hs.ne', mul_comm k, sum_sub_distrib, ← sum_mul, sub_eq_iff_eq_add,
    sub_eq_iff_eq_add, add_comm B]

/-- Only the observations strictly above the level need to be checked, and only
when their total weight is positive. -/
theorem loss_le_of_tail (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B)
    (h : 0 < ∑ i ∈ univ.filter (fun i ↦ k < z i), w i →
      bound w z B (univ.filter fun i ↦ k < z i) ≤ k) :
    loss w z k ≤ B := by
  rw [loss_eq_sum_filter]
  rcases (sum_nonneg (s := univ.filter fun i ↦ k < z i) fun i _ ↦ hw i).eq_or_lt with he | hs
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hw i)).mp he.symm
    rw [sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]]
    exact hB
  · exact (bound_le_iff w z B k hs).mp (h hs)

/-- Positive-weight group bounds characterize feasibility, including when all
weights vanish and the condition on groups is vacuous. -/
theorem loss_le_iff (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) :
    loss w z k ≤ B ↔ ∀ s : Finset ι, 0 < ∑ i ∈ s, w i → bound w z B s ≤ k :=
  ⟨fun h s hs ↦ (bound_le_iff w z B k hs).mpr ((sum_le_loss w z k hw s).trans h),
    fun h ↦ loss_le_of_tail w z B k hw hB (h _)⟩

/-- A maximizing group must include every positive-weight observation strictly
above the level and exclude every positive-weight observation strictly below it.
Ties and zero-weight observations are unrestricted. -/
theorem sum_eq_loss_iff (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    ∑ i ∈ s, w i * (z i - k) = loss w z k ↔
      (∀ i, 0 < w i → k < z i → i ∈ s) ∧ (∀ i ∈ s, 0 < w i → k ≤ z i) := by
  classical
  have hsum : ∑ i, (if i ∈ s then w i * (z i - k) else 0) =
      ∑ i ∈ s, w i * (z i - k) := by
    rw [← sum_filter]
    simp
  have hle (i : ι) : (if i ∈ s then w i * (z i - k) else 0) ≤
      w i * max (z i - k) 0 := by
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
    · exact mul_nonneg (hw i) (le_max_right _ _)
  have hterm (i : ι) :
      w i * max (z i - k) 0 - (if i ∈ s then w i * (z i - k) else 0) = 0 ↔
        (0 < w i → k < z i → i ∈ s) ∧ (i ∈ s → 0 < w i → k ≤ z i) := by
    rcases (hw i).eq_or_lt with hz | hp
    · simp [← hz]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, sub_eq_zero, mul_right_inj' hp.ne', max_eq_left_iff, sub_nonneg]
      simp [hi, hp]
    · rw [ite_eq_right hi, sub_zero, mul_eq_zero, or_iff_right hp.ne', max_eq_right_iff,
        sub_nonpos]
      simp [hi, hp, not_lt]
  rw [← hsum, eq_comm, ← sub_eq_zero, loss, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hle i))]
  simp only [mem_univ, true_implies, hterm, forall_and]

/-- One positive-weight group certifies the least feasible level. At that level
the allowance is exhausted, even if it is zero. -/
theorem exists_threshold (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hpos : 0 < ∑ i, w i) :
    ∃ s : Finset ι, (0 < ∑ i ∈ s, w i) ∧ loss w z (bound w z B s) = B ∧
      ∀ k, loss w z k ≤ B ↔ bound w z B s ≤ k := by
  classical
  let groups := (univ : Finset ι).powerset.filter fun s ↦ 0 < ∑ i ∈ s, w i
  have hm (s : Finset ι) : s ∈ groups ↔ 0 < ∑ i ∈ s, w i := by simp [groups]
  obtain ⟨s, hs, hmax⟩ := exists_max_image groups (bound w z B) ⟨univ, (hm _).mpr hpos⟩
  have hweight := (hm s).mp hs
  have hiff (k : K) : loss w z k ≤ B ↔ bound w z B s ≤ k := by
    rw [loss_le_iff w z B k hw hB]
    exact ⟨fun h ↦ h s hweight, fun h t ht ↦ (hmax t ((hm t).mpr ht)).trans h⟩
  refine ⟨s, hweight, le_antisymm ((hiff _).mpr le_rfl) ?_, hiff⟩
  exact ((bound_eq_iff w z B _ hweight).mp rfl).symm.le.trans (sum_le_loss w z _ hw s)

/-- Observations whose own level is feasible. This formula tests each observed
level once and avoids enumerating subsets. -/
def active : Finset ι := univ.filter fun i ↦ loss w z (z i) ≤ B

/-- The active group has positive weight and computes the sharp threshold.
Its members are exactly the observations at or above that threshold. -/
theorem active_spec (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hpos : 0 < ∑ i, w i) :
    (0 < ∑ i ∈ active w z B, w i) ∧ loss w z (bound w z B (active w z B)) = B ∧
      (∀ k, loss w z k ≤ B ↔ bound w z B (active w z B) ≤ k) ∧
      (∀ i, i ∈ active w z B ↔ bound w z B (active w z B) ≤ z i) := by
  obtain ⟨s, hs, hBinds, hiff⟩ := exists_threshold w z B hw hB hpos
  let t := bound w z B s
  have ha (i : ι) : i ∈ active w z B ↔ t ≤ z i := by
    simpa only [active, mem_filter, mem_univ, true_and] using hiff (z i)
  have hmax := (sum_eq_loss_iff w z t hw s).mp
    (((bound_eq_iff w z B t hs).mp rfl).trans hBinds.symm)
  have hpos' : 0 < ∑ i ∈ active w z B, w i := by
    obtain ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg fun i _ ↦ hw i).mp hs
    exact (sum_pos_iff_of_nonneg fun i _ ↦ hw i).mpr ⟨i, (ha i).mpr (hmax.2 i hi hp), hp⟩
  have ht : bound w z B (active w z B) = t := by
    apply (bound_eq_iff w z B t hpos').mpr
    exact ((sum_eq_loss_iff w z t hw _).mpr
      ⟨fun i _ hi ↦ (ha i).mpr hi.le, fun i hi _ ↦ (ha i).mp hi⟩).trans hBinds
  rw [ht]
  exact ⟨hpos', hBinds, hiff, ha⟩

variable {a b : K}

omit [Fintype ι] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem signed_sub (a b : K) (s : Finset ι) :
    (∑ i ∈ s, w i * (z i - a)) - (∑ i ∈ s, w i * (z i - b)) =
      (∑ i ∈ s, w i) * (b - a) := by
  rw [← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [← mul_sub, sub_sub_sub_cancel_left]

private theorem weak_tail (hw : ∀ i, 0 ≤ w i) (b : K) :
    ∑ i ∈ univ.filter (fun i ↦ b ≤ z i), w i * (z i - b) = loss w z b :=
  (sum_eq_loss_iff w z b hw _).2
    ⟨fun _ _ hi ↦ mem_filter.mpr ⟨mem_univ _, hi.le⟩, fun _ hi _ ↦ (mem_filter.mp hi).2⟩

/-- Between two levels the fall in loss is bounded by the mass weakly above
the upper endpoint and the mass strictly above the lower endpoint, each times
the width. The supporting affine bounds also hold for reversed endpoints. -/
theorem loss_sub_bounds (hw : ∀ i, 0 ≤ w i) (a b : K) :
    (∑ i ∈ univ.filter (fun i ↦ b ≤ z i), w i) * (b - a) ≤ loss w z a - loss w z b ∧
    loss w z a - loss w z b ≤ (∑ i ∈ univ.filter (fun i ↦ a < z i), w i) * (b - a) := by
  rw [← signed_sub, ← signed_sub, weak_tail w z hw b, ← loss_eq_sum_filter w z a]
  exact ⟨sub_le_sub (sum_le_loss w z a hw _) le_rfl, sub_le_sub le_rfl (sum_le_loss w z b hw _)⟩

/-- The weak upper tail gives the exact change iff no observation with positive
weight lies strictly between the endpoints. Atoms at either endpoint are allowed. -/
theorem loss_sub_eq_iff (hw : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    loss w z a - loss w z b = (∑ i ∈ univ.filter (fun i ↦ b ≤ z i), w i) * (b - a) ↔
      ∀ i, 0 < w i → a < z i → b ≤ z i := by
  rw [← signed_sub, weak_tail w z hw b, sub_left_inj, eq_comm, sum_eq_loss_iff w z a hw]
  exact ⟨fun h i hwi hi ↦ (mem_filter.mp (h.1 i hwi hi)).2,
    fun h ↦ ⟨fun i hwi hi ↦ mem_filter.mpr ⟨mem_univ _, h i hwi hi⟩,
      fun i hi _ ↦ hab.trans (mem_filter.mp hi).2⟩⟩

/-- Raising the threshold strictly reduces every positive aggregate loss. -/
theorem loss_lt_of_pos (hw : ∀ i, 0 ≤ w i) (hab : a < b) (ha : 0 < loss w z a) :
    loss w z b < loss w z a := by
  unfold loss at *
  obtain ⟨i, hi, hpos⟩ := (sum_pos_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hw i) (le_max_right (z i - a) 0))).mp ha
  refine sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub le_rfl hab.le) le_rfl) (hw j)) ⟨i, hi, ?_⟩
  have hwi := pos_of_mul_pos_left hpos (le_max_right _ _)
  have hmax := pos_of_mul_pos_right hpos (hw i)
  exact mul_lt_mul_of_pos_left (max_lt
    ((sub_lt_sub_left hab _).trans_le (le_max_left _ _)) hmax) hwi

end MathEconLib.WeightedShortfall
