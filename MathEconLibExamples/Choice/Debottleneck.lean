/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLibExamples.Choice.SerialExpansion
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators

/-!
# Computing serial capacity investments

Test each installed capacity as a target for the whole line. The affordable targets
identify all stages at or below optimal output, including ties. The bound of that
single group gives the rate. Buying the shortfalls exhausts the budget.

This takes one sum per candidate stage followed by two sums for the rate. The
existence proof uses arbitrary subsets, but the executable definitions never list
them. Evaluate the rate once before mapping the shortfall rule over the stages.
See [#1480](https://github.com/matheconlib/matheconlib/issues/1480).
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.SerialExpansion

open Finset MathEconLib MathEconLib.Preferences

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (c p : ι → K) (B : K)

/-- Stages whose current capacity is affordable as a common production rate. -/
def affordable : Finset ι := univ.filter fun i ↦ spend c p (c i) ≤ B

/-- Compute throughput using the affordable group only. -/
def rate : K := bound c p B (affordable c p B)

/-- Additional physical capacity to buy at each stage. -/
def additions : ι → K :=
  let q := rate c p B
  fun i ↦ max 0 (q - c i)

/-- With positive total price, the computed rate maximizes attainable output
and costs exactly the budget. The affordable group includes precisely the
stages at or below this rate, including any free stages at those capacities. -/
theorem rate_spec_of_sum_pos (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hB : 0 ≤ B) (hprice : 0 < ∑ i, p i) :
    rate c p B ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) ∧
    spend c p (rate c p B) = B ∧
    ∀ i, i ∈ affordable c p B ↔ c i ≤ rate c p B := by
  obtain ⟨s, hs, hq⟩ := exists_attainable_bound_of_sum_pos c p B hc hp hB hprice
  let q := bound c p B s
  have hopt : q ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) :=
    (mem_maximizers_iff_positive_bounds c p B q hc hp hB hprice).mpr ⟨hq, s, hs, rfl⟩
  have hcost : spend c p q = B := by
    refine le_antisymm ((mem_attainable_iff c p B q hp).mp hq).2 ?_
    have he : q * (∑ i ∈ s, p i) = B + ∑ i ∈ s, p i * c i :=
      div_mul_cancel₀ _ hs.ne'
    calc
      B = ∑ i ∈ s, p i * (q - c i) := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, ← sum_mul, mul_comm _ q, he, add_sub_cancel_right]
      _ ≤ ∑ i ∈ s, p i * max 0 (q - c i) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i)
      _ ≤ spend c p q :=
        sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hp i) (le_max_left _ _)
  have ha (i : ι) : i ∈ affordable c p B ↔ c i ≤ q := by
    simp only [affordable, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ((Choice.mem_maximizers_ofUtility id).mp hopt).2
        ((mem_attainable_iff c p B _ hp).mpr ⟨hc i, h⟩)
    · intro hi
      obtain ⟨_, x, hx, hr, hb⟩ := hq
      exact ((mem_attainable_iff c p B _ hp).mp
        ⟨hc i, x, hx, fun j ↦ hi.trans (hr j), hb⟩).2
  have hpos : 0 < ∑ i ∈ affordable c p B, p i := by
    let paid := univ.filter fun i ↦ 0 < p i
    obtain ⟨j, hj, hjpos⟩ := (sum_pos_iff_of_nonneg (fun i _ ↦ hp i)).mp hprice
    obtain ⟨i, hi, hmin⟩ := exists_min_image paid c ⟨j, mem_filter.mpr ⟨hj, hjpos⟩⟩
    have hfree : spend c p (c i) = 0 := by
      apply sum_eq_zero
      intro k _
      rcases (hp k).eq_or_lt with hk | hk
      · rw [← hk, zero_mul]
      · rw [max_eq_left (sub_nonpos.mpr (hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩))), mul_zero]
    exact sum_pos' (fun i _ ↦ hp i)
      ⟨i, mem_filter.mpr ⟨mem_univ _, hfree.le.trans hB⟩, (mem_filter.mp hi).2⟩
  have he : ∑ i ∈ affordable c p B, p i * (q - c i) = B := by
    refine Eq.trans ?_ hcost
    unfold spend
    refine Eq.trans ?_ (sum_subset (subset_univ (affordable c p B)) ?_)
    · exact sum_congr rfl fun i hi ↦ by rw [max_eq_right (sub_nonneg.mpr ((ha i).mp hi))]
    · intro i _ hi
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge (mt (ha i).mpr hi))), mul_zero]
  have hr : q = rate c p B := by
    simp_rw [mul_sub] at he
    rw [sum_sub_distrib, ← sum_mul, sub_eq_iff_eq_add] at he
    exact (eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans he)
  rw [← hr]
  exact ⟨hopt, hcost, ha⟩

/-- A plan supporting the computed rate buys the shortfall at each paid stage
and may buy any amount at or above the shortfall at a free stage. -/
theorem plan_iff_of_sum_pos (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hB : 0 ≤ B) (hprice : 0 < ∑ i, p i) (x : ι → K) :
    ((∀ i, 0 ≤ x i) ∧ (∀ i, rate c p B ≤ c i + x i) ∧ ∑ i, p i * x i ≤ B) ↔
      (∀ i, additions c p B i ≤ x i) ∧ (∀ i, 0 < p i → x i = additions c p B i) := by
  have hs : ∑ i, p i * additions c p B i = B := (rate_spec_of_sum_pos c p B hc hp hB hprice).2.1
  constructor
  · rintro ⟨hx, hr, hb⟩
    have hle (i : ι) : additions c p B i ≤ x i :=
      max_le (hx i) (sub_le_iff_le_add'.mpr (hr i))
    refine ⟨hle, fun i hpi ↦ ?_⟩
    refine (hle i).eq_of_not_lt ?_ |>.symm
    intro hi
    exact (not_lt_of_ge (hb.trans hs.ge)) (sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hp j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi hpi⟩)
  · rintro ⟨hle, heq⟩
    refine ⟨fun i ↦ (le_max_left _ _).trans (hle i), fun i ↦
      sub_le_iff_le_add'.mp ((le_max_right _ _).trans (hle i)), ?_⟩
    rw [← hs]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    · rw [heq i hi]

variable [Nonempty ι] (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 < p i) (hB : 0 ≤ B)

include hc hp hB

/-- The computed rate maximizes attainable output and costs exactly B.
The affordable group consists precisely of stages at or below this rate. -/
theorem rate_spec :
    rate c p B ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) ∧
    spend c p (rate c p B) = B ∧
    ∀ i, i ∈ affordable c p B ↔ c i ≤ rate c p B :=
  rate_spec_of_sum_pos c p B hc (fun i ↦ (hp i).le) hB (sum_pos (fun i _ ↦ hp i) univ_nonempty)

/-- The unique nonnegative plan supporting the computed rate within budget. -/
theorem plan_iff (x : ι → K) :
    ((∀ i, 0 ≤ x i) ∧ (∀ i, rate c p B ≤ c i + x i) ∧ ∑ i, p i * x i ≤ B) ↔
      x = additions c p B := by
  rw [plan_iff_of_sum_pos c p B hc (fun i ↦ (hp i).le) hB
    (sum_pos (fun i _ ↦ hp i) univ_nonempty)]
  constructor
  · exact fun h ↦ funext fun i ↦ h.2 i (hp i)
  · rintro rfl
    exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩

omit hc hp hB

/-- The third stage joins the first two as the budget grows. At the breakpoint
it belongs to the affordable group but needs no expansion. -/
example :
    let c : Fin 3 → ℚ := fun i ↦ if i = 2 then 14 else 10
    let p : Fin 3 → ℚ := fun _ ↦ 1
    rate c p 6 = 13 ∧ additions c p 6 2 = 0 ∧
      rate c p 8 = 14 ∧ additions c p 8 2 = 0 ∧
      rate c p 14 = 16 ∧ additions c p 14 2 = 2 := by
  decide +kernel

/-- With prices one and three, an extra half unit at each stage costs two. -/
example :
    let c : Bool → ℚ := fun _ ↦ 5
    let p : Bool → ℚ := fun i ↦ if i then 3 else 1
    rate c p 0 = 5 ∧ additions c p 2 true = 1 / 2 ∧ additions c p 2 false = 1 / 2 := by
  decide +kernel

/-- A free stage at rate one can expand up to the paid stage's installed rate
at zero budget. A budget of four then buys another two units of throughput. -/
example :
    let c : Bool → ℚ := fun i ↦ if i then 5 else 1
    let p : Bool → ℚ := fun i ↦ if i then 2 else 0
    rate c p 0 = 5 ∧ additions c p 0 false = 4 ∧
      rate c p 4 = 7 ∧ additions c p 4 false = 6 ∧ additions c p 4 true = 2 := by
  decide +kernel

end MathEconLib.Examples.Choice.SerialExpansion
