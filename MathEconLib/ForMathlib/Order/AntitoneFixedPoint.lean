/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing fixed points of antitone responses

Suppose a monotone function F maps a cutoff to a response. Two policies K and L
give consistent rates f and g. If L is antitone, we can compare the two equilibrium
cutoffs by evaluating both policies at f. The first policy needs no monotonicity.

An antitone response on a set of real numbers also gives an error certificate.
Sven Hardy Benson suggested the fixed-point bound in his
[review](https://github.com/matheconlib/matheconlib/pull/1892#pullrequestreview-6540348374).
The two-point inequality applies even when neither point is fixed.
-/

@[expose] public section

namespace AntitoneOn

section Comparison

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Set α}
  {F : β → α} {K L : α → β} {f g : α}

/-- Compare cutoffs after both responses have adjusted by checking the second
policy at the first fixed point. Both policies use the same response function. -/
theorem le_iff_le_at_fixedPoint (ha : AntitoneOn L s) (hm : Monotone F)
    (hf : f ∈ s) (hg : g ∈ s) (he : F (K f) = f) (hd : F (L g) = g) :
    K f ≤ L g ↔ K f ≤ L f := by
  constructor
  · intro h
    have hfg : f ≤ g := he.symm.le.trans ((hm h).trans hd.le)
    exact h.trans (ha hf hg hfg)
  · intro h
    by_contra! hlt
    have hgf : g ≤ f := hd.symm.le.trans ((hm hlt.le).trans he.le)
    exact hlt.not_ge (h.trans (ha hg hf hgf))

/-- If a new cutoff is strictly larger at the initial rate, it remains strictly larger
at the new fixed point. -/
theorem lt_of_lt_at_fixedPoint (ha : AntitoneOn L s) (hm : Monotone F)
    (hf : f ∈ s) (hg : g ∈ s) (he : F (K f) = f) (hd : F (L g) = g)
    (h : K f < L f) : K f < L g := by
  by_contra! hle
  have hgf : g ≤ f := hd.symm.le.trans ((hm hle).trans he.le)
  exact h.not_ge ((ha hg hf hgf).trans hle)

end Comparison

/-- Any two trial values satisfy this inequality. It gives an error bound at a
fixed point without assuming continuity, a density, or convergence of iteration. -/
theorem abs_sub_le_abs_sub_residual {s : Set ℝ} {F : ℝ → ℝ} (ha : AntitoneOn F s)
    {f g : ℝ} (hf : f ∈ s) (hg : g ∈ s) :
    |f - g| ≤ |(F f - f) - (F g - g)| := by
  rcases le_total f g with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_trans (by linarith [ha hf hg h] : -(f - g) ≤ (F f - f) - (F g - g)) (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (by linarith [ha hg hf h] : f - g ≤ -((F f - f) - (F g - g))) (neg_le_abs _)

/-- At a fixed point g the absolute residual at f bounds the error in f. -/
theorem abs_sub_le_abs_residual_of_fixedPoint {s : Set ℝ} {F : ℝ → ℝ} (ha : AntitoneOn F s)
    {f g : ℝ} (hf : f ∈ s) (hg : g ∈ s) (he : F g = g) : |f - g| ≤ |F f - f| := by
  simpa only [he, sub_self, sub_zero] using abs_sub_le_abs_sub_residual ha hf hg

end AntitoneOn
