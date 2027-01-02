/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Sharing renewable curtailment

A system operator must cut a fraction of aggregate available output. A common ceiling
bounds the fraction lost by each generator. Multiplication avoids division at idle plants.
This is a fairness criterion for a single node with no transmission constraints.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Curtailment

variable {I : Type*} [Fintype I] {a x : I → ℝ} {r b : ℝ}

/-- Cuts respect available output and cover at least the required reduction. -/
def feasible (a : I → ℝ) (r : ℝ) : Set (I → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc 0 (a i)) ∧ r * ∑ i, a i ≤ ∑ i, x i}

/-- A uniform fractional cut meets the target exactly. -/
theorem proportional (ha : ∀ i, 0 ≤ a i) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (fun i ↦ r * a i) ∈ feasible a r := by
  refine ⟨fun i ↦ ⟨mul_nonneg hr.1 (ha i), ?_⟩, by rw [Finset.mul_sum]⟩
  exact mul_le_of_le_one_left (ha i) hr.2

/-- No policy can offer a smaller ceiling when there is power to curtail. -/
theorem lower_bound (hs : 0 < ∑ i, a i) (hx : x ∈ feasible a r)
    (hb : ∀ i, x i ≤ b * a i) : r ≤ b := by
  apply le_of_mul_le_mul_right _ hs
  exact hx.2.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hb i)

/-- Attaining the target ceiling forces every cut, including at zero-output plants. -/
theorem unique (hx : x ∈ feasible a r) (hb : ∀ i, x i ≤ r * a i) :
    x = fun i ↦ r * a i := by
  have hn (i : I) : 0 ≤ r * a i - x i := sub_nonneg.mpr (hb i)
  have hz : ∑ i, (r * a i - x i) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ ↦ hn i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_nonpos.mpr hx.2
  funext i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hz i
    (Finset.mem_univ i))).symm

/-- This characterizes every achievable ceiling, even if some plants are idle. -/
theorem ceiling_iff (ha : ∀ i, 0 ≤ a i) (hs : 0 < ∑ i, a i) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∃ x ∈ feasible a r, ∀ i, x i ≤ b * a i) ↔ r ≤ b := by
  constructor
  · rintro ⟨x, hx, hb⟩
    exact lower_bound hs hx hb
  · exact fun h ↦ ⟨_, proportional ha hr, fun i ↦ mul_le_mul_of_nonneg_right h (ha i)⟩

example (x : Bool → ℝ) (hx : x ∈ feasible (fun i ↦ if i then 20 else 80) (1 / 4))
    (hb : ∀ i, x i ≤ 1 / 4 * (if i then 20 else 80)) : x true = 5 ∧ x false = 20 := by
  rw [unique hx hb]
  norm_num

end MathEconLibExamples.Curtailment
