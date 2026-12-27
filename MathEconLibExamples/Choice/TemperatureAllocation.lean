/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocating temperature drop in a multiple-effect evaporator

At fixed duty Q and transfer coefficient U, an effect with constant driving difference x
requires area Q / (U x). With annual price c per unit area, take a = c Q / U.
The usable drop T is net of fixed losses. All effects are active and the model allows
continuous areas without minimum approach constraints.

The square-root rule minimizes annual area cost. The gap prices both unused temperature
drop and deviations from the rule. The same argument applies to any positive reciprocal
costs sharing one divisible resource.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.TemperatureAllocation

open MathEconLib.Preferences

variable {ι : Type*} [Fintype ι] (a : ι → ℝ) (T : ℝ)

/-- Annual area cost at the proposed driving differences. -/
def cost (x : ι → ℝ) : ℝ := ∑ i, a i / x i

/-- Every active effect gets a positive drop. Unused drop is allowed. -/
def feasible : Set (ι → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ T}

/-- The square of this normalization factor prices unused drop. -/
def rate : ℝ := (∑ i, Real.sqrt (a i)) / T

/-- Allocate drop in proportion to the square root of each cost coefficient. -/
def split (i : ι) : ℝ := Real.sqrt (a i) / rate a T

variable {a T} {x : ι → ℝ}

/-- Exact cost penalty, including the cost of leaving part of the budget idle. -/
theorem cost_gap (ha : ∀ i, 0 < a i) (hT : 0 < T) (hx : x ∈ feasible T) :
    cost a x - (∑ i, Real.sqrt (a i)) ^ 2 / T =
      (∑ i, (Real.sqrt (a i) - rate a T * x i) ^ 2 / x i) +
        rate a T ^ 2 * (T - ∑ i, x i) := by
  have term (i : ι) :
      (Real.sqrt (a i) - rate a T * x i) ^ 2 / x i =
        a i / x i - 2 * rate a T * Real.sqrt (a i) + rate a T ^ 2 * x i := by
    have hi := hx.1 i
    field_simp
    nlinarith [Real.sq_sqrt (ha i).le]
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cost]
  unfold rate
  field_simp
  ring

/-- The lower bound holds even if some temperature drop goes unused. -/
theorem lower_bound (ha : ∀ i, 0 < a i) (hT : 0 < T) (hx : x ∈ feasible T) :
    (∑ i, Real.sqrt (a i)) ^ 2 / T ≤ cost a x := by
  rw [← sub_nonneg, cost_gap ha hT hx]
  exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hx.1 i).le)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))

variable [Nonempty ι]

theorem rate_pos (ha : ∀ i, 0 < a i) (hT : 0 < T) : 0 < rate a T :=
  div_pos (Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (ha i)) Finset.univ_nonempty) hT

theorem sum_split (ha : ∀ i, 0 < a i) (hT : 0 < T) : ∑ i, split a T i = T := by
  simp only [split, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  rw [div_eq_iff (rate_pos ha hT).ne', mul_comm, rate, div_mul_cancel₀ _ hT.ne']

theorem split_mem (ha : ∀ i, 0 < a i) (hT : 0 < T) : split a T ∈ feasible T :=
  ⟨fun i => div_pos (Real.sqrt_pos.2 (ha i)) (rate_pos ha hT), (sum_split ha hT).le⟩

theorem cost_split (ha : ∀ i, 0 < a i) (hT : 0 < T) :
    cost a (split a T) = (∑ i, Real.sqrt (a i)) ^ 2 / T := by
  rw [← sub_eq_zero, cost_gap ha hT (split_mem ha hT), sum_split ha hT]
  simp [split, mul_div_cancel₀ _ (rate_pos ha hT).ne']

/-- The square-root allocation is the only feasible maximizer of negative cost. -/
theorem mem_maximizers_iff (ha : ∀ i, 0 < a i) (hT : 0 < T) :
    x ∈ MathEconLib.Choice.maximizers (Preference.ofUtility fun y => -cost a y)
      (feasible T) ↔ x = split a T := by
  change (x ∈ feasible T ∧ ∀ y ∈ feasible T, -cost a y ≤ -cost a x) ↔ _
  constructor
  · rintro ⟨hx, h⟩
    have hu := neg_le_neg_iff.mp (h _ (split_mem ha hT))
    rw [cost_split ha hT] at hu
    have hz := sub_eq_zero.mpr (hu.antisymm (lower_bound ha hT hx))
    rw [cost_gap ha hT hx] at hz
    have hs := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hx.1 i).le)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))).mp hz
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => div_nonneg (sq_nonneg _) (hx.1 j).le)).mp hs.1 i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at hi
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (hi.resolve_right (hx.1 i).ne'))
    rw [split, he, mul_div_cancel_left₀ _ (rate_pos ha hT).ne']
  · rintro rfl
    refine ⟨split_mem ha hT, fun y hy => neg_le_neg ?_⟩
    rw [cost_split ha hT]
    exact lower_bound ha hT hy

/-- An annual cost ceiling admits a design exactly when it covers the attained minimum. -/
theorem exists_affordable_iff (ha : ∀ i, 0 < a i) (hT : 0 < T) (B : ℝ) :
    (∃ x ∈ feasible T, cost a x ≤ B) ↔ (∑ i, Real.sqrt (a i)) ^ 2 ≤ B * T := by
  rw [← div_le_iff₀ hT]
  constructor
  · rintro ⟨x, hx, hB⟩
    exact (lower_bound ha hT hx).trans hB
  · exact fun h => ⟨split a T, split_mem ha hT, (cost_split ha hT).le.trans h⟩

end MathEconLib.Examples.Choice.TemperatureAllocation
