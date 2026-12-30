/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Neighbor comparisons on finite intervals of natural numbers

For a score with nonincreasing forward increments on the feasible steps of a natural-number
interval, bounds on the gains from moving one step in either direction give distance-scaled
bounds on the gain of every feasible alternative. When neither feasible neighbor improves the
score, the chosen point is a global maximizer. The comparison is weak and retains ties.

The directional bound generalizes Sven Hardy Benson's `ReserveCertificate.interval_bound` from
the [reserve-target certificate](https://github.com/matheconlib/matheconlib/pull/1352).
-/

public section

namespace MathEconLib.Optimization

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
  {f : ℕ → α} {lo hi t j : ℕ} {L U : α}

/-- With nonincreasing feasible forward increments, the gain at `j` over the target `t` is bounded
by the step distance times the allowance for that direction. `L` bounds moving left from `t`
when `lo < t`, and `U` bounds moving right when `t < hi`. Allowances may be signed. -/
theorem sub_le_nsmul_neighbor_gains_of_antitoneOn
    (hc : AntitoneOn (fun i ↦ f (i + 1) - f i) (Set.Ico lo hi))
    (ht : t ∈ Set.Icc lo hi) (hl : lo < t → f (t - 1) - f t ≤ L)
    (hu : t < hi → f (t + 1) - f t ≤ U) (hj : j ∈ Set.Icc lo hi) :
    f j - f t ≤ (t - j) • L + (j - t) • U := by
  rcases lt_trichotomy j t with h | rfl | h
  · have hprev : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
    have hlt := hj.1.trans_lt h
    have hp : t - 1 ∈ Set.Ico lo hi := ⟨by omega, (by omega : t - 1 < t).trans_le ht.2⟩
    simp only [Nat.sub_eq_zero_of_le h.le, zero_nsmul, add_zero]
    calc
      f j - f t = ∑ i ∈ Finset.Ico j t, (f i - f (i + 1)) := by
        rw [← neg_sub (f t) (f j), ← Finset.sum_Ico_sub f h.le, ← Finset.sum_neg_distrib]
        simp only [neg_sub]
      _ ≤ ∑ _i ∈ Finset.Ico j t, L := by
        apply Finset.sum_le_sum
        intro i him
        obtain ⟨hji, hit⟩ := Finset.mem_Ico.mp him
        have hi_mem : i ∈ Set.Ico lo hi := ⟨hj.1.trans hji, hit.trans_le ht.2⟩
        have hinc := hc hi_mem hp (by omega)
        simp only [hprev] at hinc
        calc
          f i - f (i + 1) ≤ f (t - 1) - f t := by
            simpa only [neg_sub] using neg_le_neg hinc
          _ ≤ L := hl hlt
      _ = (t - j) • L := by rw [Finset.sum_const, Nat.card_Ico]
  · simp
  · have hthi := h.trans_le hj.2
    simp only [Nat.sub_eq_zero_of_le h.le, zero_nsmul, zero_add]
    calc
      f j - f t = ∑ i ∈ Finset.Ico t j, (f (i + 1) - f i) := (Finset.sum_Ico_sub f h.le).symm
      _ ≤ ∑ _i ∈ Finset.Ico t j, U := by
        apply Finset.sum_le_sum
        intro i him
        obtain ⟨hti, hij⟩ := Finset.mem_Ico.mp him
        exact (hc ⟨ht.1, hthi⟩ ⟨ht.1.trans hti, hij.trans_le hj.2⟩ hti).trans (hu hthi)
      _ = (j - t) • U := by rw [Finset.sum_const, Nat.card_Ico]

/-- A feasible point with nonincreasing forward score increments maximizes the score exactly when
each feasible neighbor has a weakly lower score. -/
theorem isMaxOn_Icc_iff_neighbor_le
    (hc : AntitoneOn (fun i ↦ f (i + 1) - f i) (Set.Ico lo hi)) (ht : t ∈ Set.Icc lo hi) :
    IsMaxOn f (Set.Icc lo hi) t ↔
      (lo < t → f (t - 1) ≤ f t) ∧ (t < hi → f (t + 1) ≤ f t) := by
  rw [isMaxOn_iff]
  constructor
  · intro hmax
    exact ⟨fun h ↦ hmax _ ⟨by omega, (Nat.sub_le _ _).trans ht.2⟩,
      fun h ↦ hmax _ ⟨ht.1.trans (Nat.le_succ _), h⟩⟩
  · rintro ⟨hl, hu⟩ j hj
    have h := sub_le_nsmul_neighbor_gains_of_antitoneOn hc ht
      (fun h ↦ sub_nonpos.mpr (hl h)) (fun h ↦ sub_nonpos.mpr (hu h)) hj
    simpa only [nsmul_zero, add_zero, sub_nonpos] using h

end MathEconLib.Optimization
