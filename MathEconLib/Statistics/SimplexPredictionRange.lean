/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexPredictionBounds
public import MathEconLib.Probability.FinDist.Convex
import Mathlib.Tactic.Linarith

/-!
# Predictions compatible with a reported fit

For a feasible report, keep every weight vector with no larger loss. This includes every
exact fit, even when some predictors coincide. A later scalar prediction on this set has
an attained interval of values. Its endpoints need not come from exact fits.

This uses [Tetsuya Kaji's proposal][proposal] and the endpoint argument in
[Victor H. Aguiar's synthetic DiD example][example] (`moment_range`).

[proposal]: https://github.com/matheconlib/matheconlib/issues/2143#issuecomment-8295396836
[example]: https://github.com/matheconlib/matheconlib/pull/1371
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Statistics.SimplexLeastSquares

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : E} {c r : ι → ℝ}

/-- With nonnegative penalties, mixing two reports cannot exceed their average loss. -/
theorem loss_mixture_le (hr : ∀ i, 0 ≤ r i) (t : unitInterval) (u v : FinDist ι) :
    loss x y c r (FinDist.mixture t u v) ≤
      (t : ℝ) * loss x y c r u + (1 - (t : ℝ)) * loss x y c r v := by
  let m := FinDist.mixture t u v
  let g := partialDeriv x y c r m
  have h (a : FinDist ι) : loss x y c r m + (a.expect g - m.expect g) ≤ loss x y c r a :=
    loss_add_expect_sub_le hr m a
  have hm : m.expect g = (t : ℝ) * u.expect g + (1 - (t : ℝ)) * v.expect g :=
    FinDist.expect_mixture t u v g
  change loss x y c r m ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h u) t.2.1,
    mul_le_mul_of_nonneg_left (h v) (sub_nonneg.mpr t.2.2), hm]

/-- All scalar predictions at or below a feasible report's loss fill a closed interval.
The later outcomes can be unrelated to the predictors. No uniqueness assumption is needed. -/
theorem exists_prediction_range (hr : ∀ i, 0 ≤ r i) (w : FinDist ι) (z : ι → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ (fun v : FinDist ι ↦ v.expect z) ''
      {v | loss x y c r v ≤ loss x y c r w} = Set.Icc lo hi := by
  let K := {v | loss x y c r v ≤ loss x y c r w}
  have hc : Continuous (loss x y c r) := by
    unfold loss
    refine (((continuous_const.sub (FinDist.continuous_expect x)).norm.pow 2).add
      (FinDist.continuous_expect c)).add (continuous_finsetSum _ fun i _ ↦ ?_)
    exact continuous_const.mul (((continuous_apply i).comp continuous_subtype_val).pow 2)
  have hk : IsCompact K := (isClosed_le hc continuous_const).isCompact
  have hn : K.Nonempty := ⟨w, by simp [K]⟩
  apply FinDist.exists_expect_range_eq_Icc hn hk _ z
  intro a ha b hb t
  apply (loss_mixture_le (x := x) (y := y) (c := c) hr t a b).trans
  change loss x y c r a ≤ loss x y c r w at ha
  change loss x y c r b ≤ loss x y c r w at hb
  linarith only [mul_le_mul_of_nonneg_left ha t.2.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr t.2.2)]

end MathEconLib.Statistics.SimplexLeastSquares
