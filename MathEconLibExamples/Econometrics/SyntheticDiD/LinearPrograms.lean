/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexPredictionRange
public import MathEconLibExamples.Econometrics.SyntheticDiD.Contrasts
public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Ties
public import MathEconLibExamples.Econometrics.SyntheticDiD.Range

/-!
# Diagnosing ties by linear programming

After one exact fit, all other unpenalized fits match the same predictor contrasts.
A second nonlinear optimization is unnecessary. The bounds on the estimate are
the minimum and maximum of a linear objective on a simplex with moment equalities.
No strict positivity of individual weights is required.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- The range of any linear functional over optimizers is a nonempty closed
interval. With positive ridge the two endpoints coincide. -/
theorem fit_range {X J : Type*} [Fintype X] [Fintype J] {x : X → J → ℝ}
    {y : J → ℝ} {r : ℝ} {w : FinDist X} {a : ℝ} (hr : 0 ≤ r)
    (hw : IsFit x y r w a) (j₀ : J) (f : X → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧
      (fun v : FinDist X ↦ v.expect f) '' {v | ∃ b, IsFit x y r v b} = Set.Icc lo hi := by
  let : Nonempty J := ⟨j₀⟩
  let L := MathEconLib.Statistics.SimplexLeastSquares.loss
    (fun i ↦ Profile.centered (x i)) (Profile.centered y) (fun _ ↦ 0) (fun _ ↦ r)
  have hmin : ∀ v, L w ≤ L v := ((Profile.isFit_iff x y r w a).mp hw).2
  have he : {v | ∃ b, IsFit x y r v b} = {v | L v ≤ L w} := by
    ext v
    constructor
    · rintro ⟨b, hb⟩
      exact ((Profile.isFit_iff x y r v b).mp hb).2 w
    · intro hv
      exact ⟨intercept x y v, (Profile.isFit_iff x y r v _).mpr
        ⟨sum_residual_intercept x y v, fun u ↦ le_trans hv (hmin u)⟩⟩
  rw [he]
  exact MathEconLib.Statistics.SimplexLeastSquares.exists_prediction_range
    (x := fun i ↦ Profile.centered (x i)) (y := Profile.centered y) (c := fun _ ↦ 0)
    (fun _ ↦ hr) w f

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- With a unique donor fit from a positive penalty, one optimal time vector and
an arbitrary anchor donor describe the *entire* set of estimates. The right-hand
side is the image of a polytope under a linear functional. -/
theorem estimates_eq_timeLP {Y : Panel C I B A} {r a b : ℝ} (hr : 0 < r)
    (hw : unitFit ν Y r ω a) (hl : timeFit π Y 0 l b) (c₀ : C) :
    estimates ν π Y r 0 =
      (fun v : FinDist B ↦ v.expect (timePayoff ω ν π Y)) ''
      {v | ∀ c, v.expect (fun t ↦ Y (.inl c) (.inl t) - Y (.inl c₀) (.inl t)) =
                l.expect (fun t ↦ Y (.inl c) (.inl t) - Y (.inl c₀) (.inl t))} := by
  unfold timeFit at hl
  ext θ
  constructor
  · rintro ⟨w, v, a', b', hw', hv, rfl⟩
    have he : w = ω := IsFit.weights_unique _ _ hr hw' hw
    subst w
    exact ⟨v, (hl.exists_zero_iff v c₀).mp ⟨b', hv⟩, (contrast_eq_time ω ν v π Y).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b', hb'⟩ := (hl.exists_zero_iff v c₀).mpr hv
    exact ⟨ω, v, a, b', hw, hb', contrast_eq_time ω ν v π Y⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
