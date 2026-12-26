/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Blanket plugging bonds

The operator loses one refundable bond for any nonempty set of abandoned wells.
Each well's gap is avoided plugging cost less a separately collectible charge.
Gaps add across wells. The operator can choose any subset and compares monetary payoffs.
-/

@[expose] public section

namespace MathEconLib.OilWellBond

variable {ι R : Type*} [AddCommGroup R] [LinearOrder R]

/-- A nonnegative bond leaves no strictly profitable abandonment plan. -/
def Deters (wells : Finset ι) (gap : ι → R) (bond : R) : Prop :=
  0 ≤ bond ∧ ∀ t ⊆ wells, t.Nonempty → ∑ i ∈ t, gap i ≤ bond

/-- Required collateral for selective abandonment. -/
def threshold (wells : Finset ι) (gap : ι → R) : R :=
  ∑ i ∈ wells, max (gap i) 0

/-- Skipping exactly the positive-gap wells attains the bound before forfeiture. -/
theorem sum_positive_eq_threshold (wells : Finset ι) (gap : ι → R) :
    ∑ i ∈ wells.filter (fun i => 0 < gap i), gap i = threshold wells gap := by
  rw [Finset.sum_filter, threshold]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact (max_eq_left (by assumption : 0 < gap i).le).symm
  · exact (max_eq_right (le_of_not_gt (by assumption))).symm

/-- Below the threshold, the positive-gap plan is nonempty and strictly profitable. -/
theorem profitable_abandonment {wells : Finset ι} {gap : ι → R} {bond : R}
    (hb : 0 ≤ bond) (h : bond < threshold wells gap) :
    ∃ t ⊆ wells, t.Nonempty ∧ bond < ∑ i ∈ t, gap i := by
  rw [← sum_positive_eq_threshold] at h
  refine ⟨_, Finset.filter_subset _ _, ?_, h⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h
  exact (not_lt_of_ge hb) h

variable [IsOrderedAddMonoid R]

/-- Exact weak deterrence, including the empty portfolio and ties. -/
theorem deters_iff {wells : Finset ι} {gap : ι → R} {bond : R} :
    Deters wells gap bond ↔ threshold wells gap ≤ bond := by
  constructor
  · rintro ⟨hb, h⟩
    rw [← sum_positive_eq_threshold]
    by_cases ht : (wells.filter fun i => 0 < gap i).Nonempty
    · exact h _ (Finset.filter_subset _ _) ht
    · rwa [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
  · intro h
    refine ⟨le_trans (Finset.sum_nonneg fun i _ => le_max_right (gap i) 0) h, ?_⟩
    intro t ht _
    exact (Finset.sum_le_sum fun i _ => le_max_left (gap i) 0).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => le_max_right (gap i) 0).trans h)

/-- A separate net cash requirement after total default can bind even with deterrence. -/
theorem deters_and_funds_iff {wells : Finset ι} {gap : ι → R} {bond need : R} :
    Deters wells gap bond ∧ need ≤ bond ↔ max (threshold wells gap) need ≤ bond := by
  rw [deters_iff, max_le_iff]

-- The all-wells test accepts five. Selective abandonment requires ten.
example : (∑ i ∈ ({7, -5, 3} : Finset ℤ), i) = 5 ∧
    ∀ b : ℤ, Deters {7, -5, 3} id b ↔ 10 ≤ b := by
  simp only [deters_iff, threshold, id_eq]
  norm_num [Finset.sum_insert, max_def]

end MathEconLib.OilWellBond
