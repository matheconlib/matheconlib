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

variable [Nonempty ι] (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 < p i) (hB : 0 ≤ B)

include hc hp hB

/-- The computed rate maximizes attainable output and costs exactly B.
The affordable group consists precisely of stages at or below this rate. -/
theorem rate_spec :
    rate c p B ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) ∧
    spend c p (rate c p B) = B ∧
    ∀ i, i ∈ affordable c p B ↔ c i ≤ rate c p B := by
  have hp₀ := fun i ↦ (hp i).le
  have hprice : 0 < ∑ i, p i := sum_pos (fun i _ ↦ hp i) univ_nonempty
  have ha : WeightedShortfall.active p (-c) B = affordable c p B := by
    simp only [WeightedShortfall.active, affordable, Pi.neg_apply, loss_neg]
  obtain ⟨hpos, hcost, hmax, hgroup⟩ := WeightedShortfall.active_spec p (-c) B hp₀ hB hprice
  simp only [ha, bound_neg, loss_neg, Pi.neg_apply, neg_le_neg_iff] at hpos hcost hgroup
  refine ⟨(Choice.mem_maximizers_ofUtility id).mpr ⟨?_, ?_⟩, hcost, hgroup⟩
  · refine (mem_attainable_iff c p B _ hp₀).mpr ⟨?_, hcost.le⟩
    exact div_nonneg (add_nonneg hB (sum_nonneg fun i _ ↦ mul_nonneg (hp₀ i) (hc i))) hpos.le
  · intro q hq
    have h := hmax (-q)
    rw [ha, bound_neg, loss_neg, neg_le_neg_iff] at h
    exact h.mp ((mem_attainable_iff c p B q hp₀).mp hq).2

/-- A nonempty tight group consists of all stages that need expansion and any subset
of the stages whose installed capacity equals the optimal rate. -/
theorem rate_eq_bound_iff {s : Finset ι} (hs : s.Nonempty) :
    rate c p B = bound c p B s ↔
      (∀ i, c i < rate c p B → i ∈ s) ∧ (∀ i ∈ s, c i ≤ rate c p B) := by
  let q := rate c p B
  have he : WeightedShortfall.loss p (-c) (-q) = B :=
    (loss_neg c p q).trans (rate_spec c p B hc hp hB).2.1
  have h := WeightedShortfall.bound_eq_iff p (-c) B (-q) (sum_pos (fun i _ ↦ hp i) hs)
  rw [bound_neg, neg_inj, eq_comm] at h
  change q = bound c p B s ↔ _
  rw [h]
  conv_lhs => rw [← he, WeightedShortfall.sum_eq_loss_iff _ _ _ (fun i ↦ (hp i).le)]
  simp only [Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff, hp, true_implies, q]

/-- The unique nonnegative plan supporting the computed rate within budget. -/
theorem plan_iff (x : ι → K) :
    ((∀ i, 0 ≤ x i) ∧ (∀ i, rate c p B ≤ c i + x i) ∧ ∑ i, p i * x i ≤ B) ↔
      x = additions c p B := by
  have hs : ∑ i, p i * additions c p B i = B := (rate_spec c p B hc hp hB).2.1
  constructor
  · rintro ⟨hx, hr, hb⟩
    have hle (i : ι) : additions c p B i ≤ x i :=
      max_le (hx i) (sub_le_iff_le_add'.mpr (hr i))
    funext i
    refine (hle i).eq_of_not_lt ?_ |>.symm
    intro hi
    exact (not_lt_of_ge (hb.trans hs.ge)) (sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hp j).le)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi (hp i)⟩)
  · rintro rfl
    exact ⟨fun _ ↦ le_max_left _ _, fun _ ↦ sub_le_iff_le_add'.mp (le_max_right _ _), hs.le⟩

/-- The third stage joins the first two as the budget grows. At the breakpoint
it belongs to the affordable group but needs no expansion. -/
example :
    let c : Fin 3 → ℚ := fun i ↦ if i = 2 then 14 else 10
    let p : Fin 3 → ℚ := fun _ ↦ 1
    rate c p 6 = 13 ∧ additions c p 6 2 = 0 ∧
      rate c p 8 = 14 ∧ additions c p 8 2 = 0 ∧
      rate c p 14 = 16 ∧ additions c p 14 2 = 2 := by
  decide +kernel

/-- At budget eight both the first two stages and the full line certify optimality. -/
example :
    let c : Fin 3 → ℚ := fun i ↦ if i = 2 then 14 else 10
    let p : Fin 3 → ℚ := fun _ ↦ 1
    rate c p 8 = bound c p 8 {0, 1} ∧ rate c p 8 = bound c p 8 univ := by
  intro c p
  have hc : ∀ i, 0 ≤ c i := by
    dsimp only [c]
    decide +kernel
  have hp : ∀ i, 0 < p i := by
    dsimp only [p]
    decide +kernel
  have hB : (0 : ℚ) ≤ 8 := by decide +kernel
  constructor
  · apply (rate_eq_bound_iff c p 8 hc hp hB (by decide : ({0, 1} : Finset (Fin 3)).Nonempty)).2
    dsimp only [c, p]
    decide +kernel
  · apply (rate_eq_bound_iff c p 8 hc hp hB univ_nonempty).2
    dsimp only [c, p]
    decide +kernel

/-- With prices one and three, an extra half unit at each stage costs two. -/
example :
    let c : Bool → ℚ := fun _ ↦ 5
    let p : Bool → ℚ := fun i ↦ if i then 3 else 1
    rate c p 0 = 5 ∧ additions c p 2 true = 1 / 2 ∧ additions c p 2 false = 1 / 2 := by
  decide +kernel

end MathEconLib.Examples.Choice.SerialExpansion
