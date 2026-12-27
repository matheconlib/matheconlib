/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Solving binary logit feedback on all real branches

Affine log odds reduce the fixed point to the inverse of z ↦ z exp(z) + r z.
A derivative bound gives uniqueness for some games outside the contraction region.
For the r-Lambert function see István Mező and Árpád Baricz (2017),
*On the generalization of the Lambert W function*, section 3.2 of the
[working paper](https://arxiv.org/abs/1408.3999).
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing

/-- All real branches of the r-Lambert inverse at y. -/
def rLambert (r y : ℝ) : Set ℝ := {z | z * Real.exp z + r * z = y}

/-- Each real branch gives a probability and every solution gives a branch.
At zero slope the ordinary logit formula is already explicit. -/
theorem logistic_fixed_iff_lambert (a b x : ℝ) (hb : b ≠ 0) :
    x = 1 / (1 + Real.exp (-(a + b * x))) ↔
      ∃ z ∈ rLambert (Real.exp a) (-(Real.exp a) * b), x = -z / b := by
  have scale : Real.exp (-(a + b * x)) * Real.exp a = Real.exp (-(b * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [eq_div_iff (by positivity : 1 + Real.exp (-(a + b * x)) ≠ 0)]
  constructor
  · intro h
    refine ⟨-(b * x), ?_, by field_simp⟩
    change -(b * x) * Real.exp (-(b * x)) + Real.exp a * -(b * x) = _
    rw [← scale]
    linear_combination -b * Real.exp a * h
  · rintro ⟨z, hz, hx⟩
    have he : z = -(b * x) := by linarith [(eq_div_iff hb).mp hx]
    subst z
    change -(b * x) * Real.exp (-(b * x)) + Real.exp a * -(b * x) = _ at hz
    rw [← scale] at hz
    apply mul_left_cancel₀ (mul_ne_zero hb (Real.exp_pos a).ne')
    linear_combination -hz

/-- The slope of z exp(z) is bounded below by -exp(-2) everywhere. -/
theorem rLambert_single_valued {r y x z : ℝ} (hr : Real.exp (-2) < r)
    (hx : x ∈ rLambert r y) (hz : z ∈ rLambert r y) : x = z := by
  let f := fun u : ℝ ↦ u * Real.exp u + r * u
  have hd (u : ℝ) : HasDerivAt f ((1 + u) * Real.exp u + r) u := by
    convert ((hasDerivAt_id' u).mul (Real.hasDerivAt_exp u)).add
      ((hasDerivAt_id' u).const_mul r) using 1
    ring
  have sep (u v : ℝ) (huv : u < v) (he : f u = f v) : False := by
    obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_zero (f' := fun t ↦ (1 + t) * Real.exp t + r)
      huv (show Continuous f by unfold f; fun_prop).continuousOn he (fun t _ ↦ hd t)
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 - s)) (Real.exp_pos s).le
    rw [← Real.exp_add, sub_add_cancel] at h
    linarith
  have he : f x = f z := Eq.trans hx (Eq.symm hz)
  exact le_antisymm (le_of_not_gt fun h ↦ sep z x h he.symm) (le_of_not_gt fun h ↦ sep x z h he)

/-- A common increasing response has no unequal two-cycle. -/
theorem monotone_cross_response_symmetric {α : Type*} [LinearOrder α]
    {f : α → α} (hf : Monotone f) {x y : α} (hx : x = f y) (hy : y = f x) :
    x = y := by
  rcases le_total x y with h | h
  · exact le_antisymm h (by simpa only [← hx, ← hy] using hf h)
  · exact le_antisymm (by simpa only [← hx, ← hy] using hf h) h

/-- A common binary response with an increasing affine log-odds index.
For any symmetric two-action game, the intercept and slope are the profit
gap at the low action and its change across rival actions, divided by noise. -/
theorem binary_pair_iff_lambert {f : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hf : ∀ t, f t = 1 / (1 + Real.exp (-(a + b * t)))) (x y : ℝ) :
    (x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧ x = f y ∧ y = f x) ↔
      x = y ∧ ∃ z ∈ rLambert (Real.exp a) (-(Real.exp a) * b), x = -z / b := by
  have hm : Monotone f := by
    intro s t hst
    rw [hf, hf]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (Real.exp_le_exp.mpr
        (neg_le_neg (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hb.le)))))
  rw [← logistic_fixed_iff_lambert _ _ _ hb.ne', ← hf x]
  constructor
  · rintro ⟨_, _, hx, hy⟩
    have he := monotone_cross_response_symmetric hm hx hy
    exact ⟨he, hx.trans (congrArg f he.symm)⟩
  · rintro ⟨rfl, h⟩
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [h, hf]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by simp [Real.exp_pos])⟩
    exact ⟨hx, hx, h, h⟩

end MathEconLib.Examples.Econometrics.QuantalPricing
