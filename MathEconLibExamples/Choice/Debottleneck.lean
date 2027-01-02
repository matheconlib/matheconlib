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
  have ha : WeightedShortfall.active p (-c) B = affordable c p B := by
    simp only [WeightedShortfall.active, affordable, Pi.neg_apply, loss_neg]
  obtain ⟨hpos, hcost, hmax, hgroup⟩ := WeightedShortfall.active_spec p (-c) B hp hB hprice
  simp only [ha, bound_neg, loss_neg, Pi.neg_apply, neg_le_neg_iff] at hpos hcost hgroup
  refine ⟨(Choice.mem_maximizers_ofUtility id).mpr ⟨?_, ?_⟩, hcost, hgroup⟩
  · refine (mem_attainable_iff c p B _ hp).mpr ⟨?_, hcost.le⟩
    exact div_nonneg (add_nonneg hB (sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hc i))) hpos.le
  · intro q hq
    have h := hmax (-q)
    rw [ha, bound_neg, loss_neg, neg_le_neg_iff] at h
    exact h.mp ((mem_attainable_iff c p B q hp).mp hq).2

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

/-- A budget of eight raises capacities four and five to six at prices three
and two. Adding a third stage with ample installed capacity changes neither
the rate nor the cost. -/
example :
    let c : Bool → ℚ := fun i ↦ if i then 4 else 5
    let p : Bool → ℚ := fun i ↦ if i then 3 else 2
    let c' : Fin 3 → ℚ := fun i ↦ if i = 0 then 4 else if i = 1 then 5 else 100
    let p' : Fin 3 → ℚ := fun i ↦ if i = 0 then 3 else if i = 1 then 2 else 1
    rate c p 8 = 6 ∧ rate c' p' 8 = 6 ∧ additions c' p' 8 2 = 0 := by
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
