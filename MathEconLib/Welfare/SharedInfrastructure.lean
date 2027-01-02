/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sharing the cost of fixed infrastructure

Each component has a fixed cost and a set of districts that require it. For example, a
trunk sewer may serve several districts while a lateral serves just one. A service area
builds the union of its requirements and splits each component equally among its users.

The airport cost rule of Littlechild and Owen (1973), *A Simple Expression for the
Shapley Value in a Special Case*, motivates the split. Here user sets may overlap
without being nested. We take requirements as given and do not optimize routes.

`savings` decomposes the gain from joint provision by component. By `bill_lt_cost_iff`,
a group pays strictly less than its standalone cost exactly when it shares a
positive-cost component with another district in the larger area.
-/

@[expose] public section

namespace MathEconLib.Welfare.SharedInfrastructure

open Finset

variable {I E K : Type*} [DecidableEq I] [Fintype E] [Field K]
  (users : E → Finset I) (c : E → K)

/-- The standalone cost of serving the districts in S. -/
def cost (S : Finset I) : K :=
  ∑ e, if (S ∩ users e).Nonempty then c e else 0

/-- Bill for district i in service area S. Districts outside S pay nothing. -/
def charge (S : Finset I) (i : I) : K :=
  ∑ e, if i ∈ S ∩ users e then c e / ↑(S ∩ users e).card else 0

variable {S T : Finset I}

/-- Group bills count one share per participating user on each component. -/
theorem bill_eq (h : S ⊆ T) :
    ∑ i ∈ S, charge users c T i =
      ∑ e, ↑(S ∩ users e).card * (c e / ↑(T ∩ users e).card) := by
  unfold charge
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_mem, ← inter_assoc, inter_eq_left.mpr h, sum_const, nsmul_eq_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Exactly the cost of the components in use is recovered. -/
theorem budget_balance (S : Finset I) :
    ∑ i ∈ S, charge users c S i = cost users c S := by
  rw [bill_eq users c (Subset.refl S)]
  refine sum_congr rfl fun e _ => ?_
  split
  · next he => exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr he)).ne'
  · next he => simp [not_nonempty_iff_eq_empty.mp he]

/-- Standalone cost less the bill in a larger area, by component. -/
theorem savings (h : S ⊆ T) :
    cost users c S - ∑ i ∈ S, charge users c T i =
      ∑ e, ↑(S ∩ users e).card *
        (c e / ↑(S ∩ users e).card - c e / ↑(T ∩ users e).card) := by
  rw [← budget_balance, bill_eq users c (Subset.refl S), bill_eq users c h, ← sum_sub_distrib]
  simp only [mul_sub]

variable {users c}

/-- Enlarging the service area weakly lowers each incumbent's assessment. -/
theorem charge_antitone (hc : ∀ e, 0 ≤ c e) (h : S ⊆ T) {i : I} (hi : i ∈ S) :
    charge users c T i ≤ charge users c S i := by
  refine sum_le_sum fun e _ => ?_
  by_cases hu : i ∈ users e
  · have hs := mem_inter.mpr ⟨hi, hu⟩
    rw [ite_eq_left (mem_inter.mpr ⟨h hi, hu⟩), ite_eq_left hs]
    exact div_le_div_of_nonneg_left (hc e) (Nat.cast_pos.mpr (card_pos.mpr ⟨i, hs⟩))
      (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right h)))
  · simp [hu]

/-- No subgroup can reduce its total bill by building its own system. -/
theorem bill_le_cost (hc : ∀ e, 0 ≤ c e) (h : S ⊆ T) :
    ∑ i ∈ S, charge users c T i ≤ cost users c S := by
  rw [← budget_balance]
  exact sum_le_sum fun _ hi => charge_antitone hc h hi

/-- Strict savings occur exactly when a positive-cost component has both
an incumbent user and an additional user. -/
theorem bill_lt_cost_iff (hc : ∀ e, 0 ≤ c e) (h : S ⊆ T) :
    ∑ i ∈ S, charge users c T i < cost users c S ↔
      ∃ e, 0 < c e ∧ (S ∩ users e).Nonempty ∧ S ∩ users e ⊂ T ∩ users e := by
  have hsub (e : E) : S ∩ users e ⊆ T ∩ users e := inter_subset_inter_right h
  rw [← sub_pos, savings users c h, sum_pos_iff_of_nonneg]
  · simp only [mem_univ, true_and]
    refine exists_congr fun e => ?_
    constructor
    · intro hp
      have he : 0 < c e := (hc e).lt_of_ne fun hz => by simp [← hz] at hp
      have hs : (S ∩ users e).Nonempty := by
        by_contra hn
        simp [not_nonempty_iff_eq_empty.mp hn] at hp
      refine ⟨he, hs, (hsub e).ssubset_of_ne ?_⟩
      intro heq
      simp [heq] at hp
    · rintro ⟨he, hs, ht⟩
      have hn : (0 : K) < ↑(S ∩ users e).card := Nat.cast_pos.mpr (card_pos.mpr hs)
      exact mul_pos hn (sub_pos.mpr
        (div_lt_div_of_pos_left he hn (Nat.cast_lt.mpr (card_lt_card ht))))
  · intro e _
    by_cases hs : (S ∩ users e).Nonempty
    · have hn : (0 : K) < ↑(S ∩ users e).card := Nat.cast_pos.mpr (card_pos.mpr hs)
      exact mul_nonneg hn.le (sub_nonneg.mpr
        (div_le_div_of_nonneg_left (hc e) hn (Nat.cast_le.mpr (card_le_card (hsub e)))))
    · simp [not_nonempty_iff_eq_empty.mp hs]

end MathEconLib.Welfare.SharedInfrastructure
