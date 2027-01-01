/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.TotalVariation

/-!
# Event characterization of finite total variation

Total variation bounds the absolute change in the probability of any event. The event on
which the first distribution has greater mass attains the bound in the positive direction.

The attainment proof adapts Sven Benson's finite mixture equality
[prototype](https://github.com/Svyable/matheconlib/pull/122).
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- The absolute difference in the probability of an event is at most total variation. -/
theorem abs_probEvent_sub_le_tv (p q : FinDist α) (A : Set α) [DecidablePred (· ∈ A)] :
    |p.probEvent A - q.probEvent A| ≤ p.tv q := by
  let f (x : α) : ℝ := if x ∈ A then 1 else 0
  have h (d : FinDist α) : d.expect f = d.probEvent A := by
    rw [expect_eq_sum, probEvent_eq_sum_ite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [f, hx]
  rw [← h p, ← h q]
  apply p.abs_expect_sub_le_tv q f
  · intro x
    dsimp [f]
    split <;> norm_num
  · intro x
    dsimp [f]
    split <;> norm_num

open scoped Classical in
/-- The event where `p` has greater point mass than `q` realizes their total variation. -/
theorem probEvent_pmf_lt_sub_eq_tv (p q : FinDist α) :
    p.probEvent {x | q.pmf x < p.pmf x} - q.probEvent {x | q.pmf x < p.pmf x} = p.tv q := by
  let w (x : α) : ℝ := p.pmf x - q.pmf x
  have hz : (∑ x, w x) = 0 := by
    simp only [w, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hdiff :
      p.probEvent {x | q.pmf x < p.pmf x} - q.probEvent {x | q.pmf x < p.pmf x} =
        ∑ x, if 0 < w x then w x else 0 := by
    rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (if q.pmf x < p.pmf x then p.pmf x else 0) -
      (if q.pmf x < p.pmf x then q.pmf x else 0) = _
    by_cases hx : q.pmf x < p.pmf x
    · have hw : 0 < w x := sub_pos.mpr hx
      simp only [ite_eq_left hx, ite_eq_left hw, w]
    · have hw : ¬ 0 < w x := mt sub_pos.mp hx
      simp only [ite_eq_right hx, ite_eq_right hw, sub_self]
  have hsum : 2 * (∑ x, if 0 < w x then w x else 0) = ∑ x, |w x| := by
    calc
      _ = ∑ x, (|w x| + w x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : 0 < w x
        · rw [ite_eq_left hx, abs_of_pos hx, two_mul]
        · rw [ite_eq_right hx, abs_of_nonpos (le_of_not_gt hx), mul_zero, neg_add_cancel]
      _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]
  rw [hdiff, tv]
  change _ = (∑ x, |w x|) / 2
  linarith only [hsum]

end MathEconLib.Probability.FinDist
