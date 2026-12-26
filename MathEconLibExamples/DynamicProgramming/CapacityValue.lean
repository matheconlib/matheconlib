/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.CapacityValue
public import MathEconLibExamples.DynamicProgramming.Harvest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How much is a larger reservoir outlet worth?

Normal release from a full reservoir earns 3 and preserves the full state.
An upgraded outlet adds a high release earning 3 + t. After high release or
a dry period the reservoir refills with probability one half. Dry periods earn
zero. Discounting by one half, the extra flow payoff must exceed 1 to cover
the lost continuation value. The upgrade is optional to operate.

The comparison is against never upgrading. The payment for installation is
made immediately, before the first operating period. The numbers are synthetic.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.Examples.DynamicProgramming.CapacityValue

/-- True marks the upgraded outlet, full state and high release respectively. -/
def dam (t : ℝ) (upgrade : Bool) : Model Bool Bool where
  menu s := if upgrade && s then Finset.univ else {false}
  available s := ⟨false, by split <;> simp⟩
  reward s a := if s then (if a then 3 + t else 3) else 0
  row s a := if s && !a then FinDist.pure true else Harvest.coin Harvest.half

/-- Discount factor in the reservoir calculation. -/
def discount : ℝ≥0 := ⟨1/2, by norm_num⟩

theorem discount_lt : discount < 1 := by
  change (1/2 : ℝ) < 1
  norm_num

private def table (d : ℝ) (s : Bool) : ℝ :=
  if s then 6 + 3/2 * d else 2 + 1/2 * d

private theorem scores (t d : ℝ) (u s a : Bool) :
    score (dam t u) discount (table d) s a =
      if s then (if a then 5 + t + d/2 else 6 + 3/4 * d) else 2 + d/2 := by
  cases s <;> cases a <;>
    norm_num [dam, score, table, show (discount : ℝ) = 1/2 from rfl,
      Harvest.half, Harvest.coin, FinDist.expect_eq_sum, FinDist.pmf,
      FinDist.pure] <;> ring

private theorem verify (t d : ℝ) (u : Bool) (π : Bool → Bool)
    (ha : ∀ s, π s ∈ (dam t u).menu s)
    (h : ∀ s, score (dam t u) discount (table d) s (π s) = table d s)
    (hu : ∀ s, ∀ a ∈ (dam t u).menu s, score (dam t u) discount (table d) s a ≤ table d s) :
    valueFunction (dam t u) discount discount_lt = table d ∧
    policyStep (dam t u) discount π (valueFunction (dam t u) discount discount_lt) =
      valueFunction (dam t u) discount discount_lt := by
  have hv : valueFunction (dam t u) discount discount_lt = table d := by
    symm
    apply (contracts (dam t u) discount discount_lt).fixedPoint_unique
    funext s
    obtain ⟨a, hm, he⟩ := attained (dam t u) discount (table d) s
    exact le_antisymm (he.trans_le (hu s a hm))
      ((h s).symm.trans_le (score_le_bellman _ _ _ _ (ha s)))
  exact ⟨hv, by rw [hv]; exact funext h⟩

private theorem normal (t : ℝ) (u : Bool) (ht : u = true → t ≤ 1) :
    valueFunction (dam t u) discount discount_lt = table 0 ∧
    policyStep (dam t u) discount (fun _ ↦ false)
      (valueFunction (dam t u) discount discount_lt) =
      valueFunction (dam t u) discount discount_lt := by
  refine verify t 0 u _ (by intro s; simp [dam]; split <;> simp) ?_ ?_
  · intro s
    cases s <;> norm_num [scores, table]
  · intro s a ha
    cases s <;> cases a <;> cases u <;> simp [dam] at ha <;>
      norm_num [scores, table]
    linarith only [ht rfl]

/-- Above the operating threshold, one unit of new capacity is supported at
price t − 1 before expansion and 3(t − 1)/4 afterward. Their capitalized values
agree because the high-release rule spends less time full. -/
theorem above_cutoff {t : ℝ} (ht : 1 ≤ t) (s : Bool) :
    valueFunction (dam t true) discount discount_lt s -
      valueFunction (dam t false) discount discount_lt s =
      (if s then (3 : ℝ)/2 else 1/2) * (t - 1) := by
  obtain ⟨vx, hx⟩ := normal t false (by simp)
  have new := verify t (t - 1) true id
    (by intro i; cases i <;> simp [dam])
    (by intro i; cases i <;> simp [scores, table] <;> ring)
    (by
      intro i a _
      cases i <;> cases a <;> simp [scores, table] <;> linarith)
  let gain := fun i : Bool ↦ (if i then (3 : ℝ)/2 else 1/2) * (t - 1)
  let load := fun (_ a : Bool) (_ : Unit) ↦ if a then (1 : ℝ) else 0
  let cap := fun i : Bool ↦ if i then (1 : ℝ) else 0
  have h := capacity_gain_bounds (dam t false) (dam t true) discount discount_lt load
    (fun _ _ ↦ 0) (fun i _ ↦ cap i) (fun _ ↦ false) id
    (fun _ _ ↦ t - 1) (fun _ _ ↦ 3/4 * (t - 1)) gain gain hx new.2
    (by simp [load]) (by simp [load, cap]) (fun _ _ ↦ sub_nonneg.mpr ht)
    (by intros; linarith)
    (by intro i; rw [vx]; cases i <;> norm_num [scores, table, load]; linarith)
    (by intro i; rw [new.1]; cases i <;> norm_num [scores, table, load, cap] <;> linarith)
    (by
      intro i
      cases i <;> norm_num [dam, gain, cap, show (discount : ℝ) = 1/2 from rfl,
        FinDist.expect_pure, Harvest.coin, Harvest.half, FinDist.expect_eq_sum,
        FinDist.pmf] <;> linarith)
    (by
      intro i
      cases i <;> norm_num [dam, gain, cap, show (discount : ℝ) = 1/2 from rfl,
        Harvest.coin, Harvest.half, FinDist.expect_eq_sum, FinDist.pmf] <;> linarith) s
  exact le_antisymm h.2 h.1

/-- Exact up-front willingness to pay, including the option to leave the outlet idle. -/
theorem investment_iff (t cost : ℝ) (s : Bool) :
    valueFunction (dam t false) discount discount_lt s ≤
      valueFunction (dam t true) discount discount_lt s - cost ↔
    cost ≤ (if s then (3 : ℝ)/2 else 1/2) * max (t - 1) 0 := by
  rcases le_total 1 t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), ← above_cutoff h s]
    constructor <;> intro <;> linarith
  · rw [(normal t false (by simp)).1, (normal t true (fun _ ↦ h)).1,
      max_eq_right (sub_nonpos.mpr h), mul_zero]
    constructor <;> intro <;> linarith

end MathEconLib.Examples.DynamicProgramming.CapacityValue
