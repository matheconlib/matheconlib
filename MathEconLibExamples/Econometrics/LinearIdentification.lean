/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Identification.Linear
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifying a contrast without identifying each coefficient

The observation map returns two population moments: the sum of the first two coefficients and
the sum of the last two. How precisely a sample estimates them is a separate question.
The difference of the moments recovers the difference of the outer coefficients.
Restricting the middle coefficient to zero makes the first coefficient identifiable too.

This is the three-coefficient example from MathEconLib design issue #924.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.LinearIdentification

open MathEconLib.Identification

/-- The observation map: two population moments, each a sum of adjacent coefficients. -/
def moments : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 + v.2.1, v.2.1 + v.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp [mul_add]

/-- The outer-coefficient contrast. -/
def contrast : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := v.1 - v.2.2
  map_add' x y := by simp; ring
  map_smul' r x := by simp [mul_sub]

/-- For every feasible observation, the contrast is identified by differencing. -/
theorem contrast_identified (p : ℝ × ℝ) (hs : ∃ v, moments v = p) :
    IsPointIdentified Set.univ moments contrast p := by
  refine (isPointIdentified_linear_iff moments contrast p hs).mpr ?_
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hx : v.1 + v.2.1 = 0 := congrArg Prod.fst hv
  have hz : v.2.1 + v.2.2 = 0 := congrArg Prod.snd hv
  change v.1 - v.2.2 = 0
  calc
    _ = (v.1 + v.2.1) - (v.2.1 + v.2.2) := by ring
    _ = 0 := by rw [hx, hz, sub_zero]

/-- The observed moments (3, 5) fix the contrast at −2. -/
theorem contrast_value : identifiedSet Set.univ moments contrast (3, 5) = {-2} := by
  let q := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
  have hq : q ∘ₗ moments = contrast := LinearMap.ext fun v ↦ by
    change (v.1 + v.2.1) - (v.2.1 + v.2.2) = v.1 - v.2.2
    ring
  have h : moments (3, 0, 5) = (3, 5) := by norm_num [moments]
  rw [show (-2 : ℝ) = 3 - 5 by norm_num]
  exact identifiedSet_eq_singleton_of_comp_eq hq ⟨(3, 0, 5), Set.mem_univ _, h⟩

/-- The same moments permit both 3 and 2 for the first coefficient. -/
theorem first_varies : ¬ IsPointIdentified Set.univ moments Prod.fst (3, 5) :=
  not_isPointIdentified_of_ne (m₁ := (3, 0, 5)) (m₂ := (2, 1, 4))
    (Set.mem_univ _) (by norm_num [moments]) (Set.mem_univ _)
    (by norm_num [moments]) (by norm_num)

/-- Restricting the middle coefficient to zero removes the ambiguity. -/
theorem first_restricted :
    IsPointIdentified {v | v.2.1 = 0} moments Prod.fst (3, 5) := by
  refine isPointIdentified_iff.mpr ⟨(3, 0, 5), rfl, by norm_num [moments], ?_⟩
  intro v hv hp
  have hx : v.1 + v.2.1 = 3 := congrArg Prod.fst hp
  change v.2.1 = 0 at hv
  simpa only [hv, add_zero] using hx

/-- A zero map cannot produce the observation one, even for a constant target. -/
theorem impossible :
    identifiedSet Set.univ (0 : ℝ →ₗ[ℝ] ℝ) (fun _ => (7 : ℝ)) 1 = ∅ := by
  rw [identifiedSet_eq_empty_iff]
  simp

end MathEconLib.Examples.Econometrics.LinearIdentification
