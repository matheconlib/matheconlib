/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Welfare.Representation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Finite weighted welfare

A feasible maximizer of weighted utility is Pareto efficient when all weights are positive.
If weights are nonnegative and at least one is positive, it is weakly Pareto efficient.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences
open scoped BigOperators

variable {I X : Type*} [Fintype I]

/-- Weighted sum of the supplied utility functions at an outcome. -/
def weightedWelfare (u : I → X → ℝ) (w : I → ℝ) (x : X) : ℝ :=
  ∑ i, w i * u i x

private theorem weightedWelfare_lt {u : I → X → ℝ} {w : I → ℝ} {x y : X}
    (hw : ∀ i, 0 ≤ w i) (hweak : ∀ i, u i x ≤ u i y)
    (hstrict : ∃ i, 0 < w i ∧ u i x < u i y) :
    weightedWelfare u w x < weightedWelfare u w y := by
  obtain ⟨i, hwi, hi⟩ := hstrict
  apply Finset.sum_lt_sum
  · exact fun j _ ↦ mul_le_mul_of_nonneg_left (hweak j) (hw j)
  · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi hwi⟩

/-- With strictly positive weights, a feasible maximizer is Pareto efficient for the
preferences represented by the supplied utilities. -/
theorem isParetoEfficient_of_isMaxOn_weightedWelfare
    {u : I → X → ℝ} {w : I → ℝ} {F : Set X} {x : X}
    (hw : ∀ i, 0 < w i) (hx : x ∈ F) (hmax : IsMaxOn (weightedWelfare u w) F x) :
    IsParetoEfficient (fun i ↦ Preference.ofUtility (u i)) F x := by
  refine (isParetoEfficient_iff _ _ _).2 ⟨hx, fun y hy h ↦ ?_⟩
  obtain ⟨hweak, i, hi⟩ := h
  have hstrict := (Preference.ofUtility_lt_iff _ _ _).mp hi
  exact (not_lt_of_ge (isMaxOn_iff.mp hmax y hy))
    (weightedWelfare_lt (fun j ↦ (hw j).le) hweak ⟨i, hw i, hstrict⟩)

/-- With nonnegative weights and at least one positive weight, a feasible maximizer is weakly
Pareto efficient for the preferences represented by the supplied utilities. -/
theorem isWeaklyParetoEfficient_of_isMaxOn_weightedWelfare
    {u : I → X → ℝ} {w : I → ℝ} {F : Set X} {x : X}
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (hx : x ∈ F)
    (hmax : IsMaxOn (weightedWelfare u w) F x) :
    IsWeaklyParetoEfficient (fun i ↦ Preference.ofUtility (u i)) F x := by
  refine (isWeaklyParetoEfficient_iff _ _ _).2 ⟨hx, fun y hy h ↦ ?_⟩
  have hlt i : u i x < u i y := (Preference.ofUtility_lt_iff _ _ _).mp (h i)
  obtain ⟨i, hi⟩ := hpos
  exact (not_lt_of_ge (isMaxOn_iff.mp hmax y hy))
    (weightedWelfare_lt hw (fun j ↦ (hlt j).le) ⟨i, hi, hlt i⟩)

end MathEconLib.Welfare
