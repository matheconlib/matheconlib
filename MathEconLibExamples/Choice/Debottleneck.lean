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
  obtain ⟨s, hs, hq⟩ := exists_attainable_bound c p B hc hp hB
  let q := bound c p B s
  have hopt : q ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) :=
    (mem_maximizers_iff c p B q hc hp hB).mpr ⟨hq, s, hs, rfl⟩
  have hn := fun i ↦ (hp i).le
  have hcost : spend c p q = B := by
    refine le_antisymm ((mem_attainable_iff c p B q hn).mp hq).2 ?_
    have he : q * (∑ i ∈ s, p i) = B + ∑ i ∈ s, p i * c i :=
      div_mul_cancel₀ _ (sum_pos (fun i _ ↦ hp i) hs).ne'
    calc
      B = ∑ i ∈ s, p i * (q - c i) := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, ← sum_mul, mul_comm _ q, he, add_sub_cancel_right]
      _ ≤ ∑ i ∈ s, p i * max 0 (q - c i) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hn i)
      _ ≤ spend c p q :=
        sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hn i) (le_max_left _ _)
  have ha (i : ι) : i ∈ affordable c p B ↔ c i ≤ q := by
    simp only [affordable, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ((Choice.mem_maximizers_ofUtility id).mp hopt).2
        ((mem_attainable_iff c p B _ hn).mpr ⟨hc i, h⟩)
    · intro hi
      obtain ⟨_, x, hx, hr, hb⟩ := hq
      exact ((mem_attainable_iff c p B _ hn).mp
        ⟨hc i, x, hx, fun j ↦ hi.trans (hr j), hb⟩).2
  have hne : (affordable c p B).Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_min_image univ c univ_nonempty
    refine ⟨i, (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
    exact le_trans (sum_nonpos fun j hj ↦ by
      rw [max_eq_left (sub_nonpos.mpr (hi j hj)), mul_zero]) hB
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
    exact (eq_div_iff (sum_pos (fun i _ ↦ hp i) hne).ne').mpr ((mul_comm _ _).trans he)
  rw [← hr]
  exact ⟨hopt, hcost, ha⟩

/-- A nonempty tight group consists of all stages that need expansion and any subset
of the stages whose installed capacity equals the optimal rate. -/
theorem rate_eq_bound_iff {s : Finset ι} (hs : s.Nonempty) :
    rate c p B = bound c p B s ↔
      (∀ i, c i < rate c p B → i ∈ s) ∧ (∀ i ∈ s, c i ≤ rate c p B) := by
  classical
  let q := rate c p B
  change q = bound c p B s ↔ (∀ i, c i < q → i ∈ s) ∧ (∀ i ∈ s, c i ≤ q)
  have hcost : spend c p q = B := (rate_spec c p B hc hp hB).2.1
  have hbind : q = bound c p B s ↔ ∑ i ∈ s, p i * (q - c i) = B := by
    rw [bound, eq_div_iff (sum_pos (fun i _ ↦ hp i) hs).ne', ← sub_eq_iff_eq_add]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, mul_comm (∑ i ∈ s, p i) q]
  have hsum : ∑ i, (if i ∈ s then p i * (q - c i) else 0) =
      ∑ i ∈ s, p i * (q - c i) := by
    rw [← sum_filter]
    simp
  have hle (i : ι) : (if i ∈ s then p i * (q - c i) else 0) ≤
      p i * max 0 (q - c i) := by
    split
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i).le
    · exact mul_nonneg (hp i).le (le_max_left _ _)
  rw [hbind, eq_comm, ← hsum, ← hcost, ← sub_eq_zero, spend, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hle i))]
  simp only [mem_univ, true_implies]
  have hterm (i : ι) :
      p i * max 0 (q - c i) - (if i ∈ s then p i * (q - c i) else 0) = 0 ↔
        (c i < q → i ∈ s) ∧ (i ∈ s → c i ≤ q) := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, sub_eq_zero, mul_right_inj' (hp i).ne', max_eq_right_iff, sub_nonneg]
      simp [hi]
    · rw [ite_eq_right hi, sub_zero, mul_eq_zero, or_iff_right (hp i).ne',
        max_eq_left_iff, sub_nonpos]
      simp [hi, not_lt]
  simp_rw [hterm, forall_and]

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
