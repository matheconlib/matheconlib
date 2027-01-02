/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Utility gains from proportional consumption increases

Convexity in log consumption makes the utility gain from a common proportional increase
weakly larger at higher consumption. No derivatives or assumptions at zero are required.

The statement follows Robert Kirkby's LeanEconomics, Analysis/RelativeRiskAversion.lean,
`RelativeRiskAversionLeOne.sub_le_sub_of_scale` (revision d349b23e, Apache-2.0).
The proof compares both short secants with the same long secant.
-/

public section

namespace MathEconLib.Decision

private theorem increment_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x y h : ℝ} (hxy : x ≤ y) (hh : 0 ≤ h) :
    f (x + h) - f x ≤ f (y + h) - f y := by
  rcases hh.eq_or_lt with he | hp
  · simp [← he]
  have hx : x < x + h := lt_add_of_pos_right _ hp
  have hy : y < y + h := lt_add_of_pos_right _ hp
  have hxy' := hxy.trans_lt hy
  have left := hf.secant_mono (Set.mem_univ x) (Set.mem_univ (x + h))
    (Set.mem_univ (y + h)) hx.ne' hxy'.ne' (add_le_add hxy (le_refl h))
  have right := hf.secant_mono (Set.mem_univ (y + h)) (Set.mem_univ x)
    (Set.mem_univ y) hxy'.ne hy.ne hxy
  rw [← neg_div_neg_eq (f x - f (y + h)) (x - (y + h)),
    ← neg_div_neg_eq (f y - f (y + h)) (y - (y + h)),
    neg_sub, neg_sub, neg_sub, neg_sub] at right
  have both := left.trans right
  rw [add_sub_cancel_left, add_sub_cancel_left] at both
  exact (div_le_div_iff_of_pos_right hp).mp both

/-- Under convexity in log consumption, scaling up by the same factor yields a weakly
larger utility gain at the larger positive consumption level. -/
theorem utilityGain_le_of_logConsumption_convex {u : ℝ → ℝ}
    (hu : ConvexOn ℝ Set.univ (fun x => u (Real.exp x)))
    {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) :
    u (k * a) - u a ≤ u (k * b) - u b := by
  have hb := ha.trans_le hab
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have h := increment_mono hu (Real.log_le_log ha hab) (Real.log_nonneg hk)
  simpa only [Real.exp_add, Real.exp_log ha, Real.exp_log hb, Real.exp_log hk',
    mul_comm a k, mul_comm b k] using h

end MathEconLib.Decision
