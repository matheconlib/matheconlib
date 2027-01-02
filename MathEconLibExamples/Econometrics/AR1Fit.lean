/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Path derivatives of smooth and strictly clipped AR(1) fits

Each observation consists of a lag and a lead. The slope is the centered cross
product divided by the centered lag sum of squares. The intercept fits the
means. The residual scale uses the degrees-of-freedom denominator `n - 2`.
`hasDerivAt_slope` differentiates the raw slope. `clippedSlope_hasDerivAt`
covers the strict branches of a symmetric cap. `fit_hasDerivAt` differentiates
the refitted intercept and scale for any supplied differentiable slope path,
including an active cap. The scale theorem assumes positive residual variance.
Clipping-boundary points and implementation agreement remain separate obligations.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.AR1Fit

variable {S : Type*} [Fintype S]

/-- The sample mean over observation pairs. -/
noncomputable def mean (x : S → ℝ) : ℝ := (∑ i, x i) / (Fintype.card S : ℝ)

/-- Centered lag variation. -/
noncomputable def centeredSumSquares (x : S → ℝ) : ℝ :=
  ∑ i, (x i - mean x) ^ 2

/-- Centered lag-lead cross product. -/
noncomputable def centeredCrossProduct (x y : S → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

/-- The smooth, unclipped least-squares slope. -/
noncomputable def slope (x y : S → ℝ) : ℝ :=
  centeredCrossProduct x y / centeredSumSquares x

/-- The intercept refitted to the sample means for a supplied slope. -/
noncomputable def intercept (x y : S → ℝ) (b : ℝ) : ℝ := mean y - b * mean x

/-- The fitted residual of an observation pair. -/
noncomputable def residual (x y : S → ℝ) (b : ℝ) (i : S) : ℝ :=
  y i - intercept x y b - b * x i

/-- Residual variance with two fitted coefficients. -/
noncomputable def residualVariance (x y : S → ℝ) (b : ℝ) : ℝ :=
  (∑ i, residual x y b i ^ 2) / ((Fintype.card S : ℝ) - 2)

/-- The residual standard deviation. -/
noncomputable def sigma (x y : S → ℝ) (b : ℝ) : ℝ := Real.sqrt (residualVariance x y b)

/-- Directional change in centered lag variation. -/
noncomputable def sumSquaresDerivative (x dx : S → ℝ) : ℝ :=
  ∑ i, 2 * (x i - mean x) * (dx i - mean dx)

/-- Directional change in the centered lag-lead cross product. -/
noncomputable def crossProductDerivative (x y dx dy : S → ℝ) : ℝ :=
  ∑ i, ((dx i - mean dx) * (y i - mean y) + (x i - mean x) * (dy i - mean dy))

/-- Quotient-rule derivative of the smooth slope. -/
noncomputable def slopeDerivative (x y dx dy : S → ℝ) : ℝ :=
  (crossProductDerivative x y dx dy * centeredSumSquares x -
    centeredCrossProduct x y * sumSquaresDerivative x dx) / centeredSumSquares x ^ 2

/-- Derivative of the fitted intercept. -/
noncomputable def interceptDerivative (x _y dx dy : S → ℝ) (b db : ℝ) : ℝ :=
  mean dy - (db * mean x + b * mean dx)

/-- Derivative of a fitted residual, including both fitted coefficients. -/
noncomputable def residualDerivative (x y dx dy : S → ℝ) (b db : ℝ) (i : S) : ℝ :=
  dy i - interceptDerivative x y dx dy b db - (db * x i + b * dx i)

/-- Derivative of the residual variance. -/
noncomputable def varianceDerivative (x y dx dy : S → ℝ) (b db : ℝ) : ℝ :=
  (∑ i, 2 * residual x y b i * residualDerivative x y dx dy b db i) /
    ((Fintype.card S : ℝ) - 2)

/-- Derivative of the residual scale on the positive-variance branch. -/
noncomputable def sigmaDerivative (x y dx dy : S → ℝ) (b db : ℝ) : ℝ :=
  varianceDerivative x y dx dy b db / (2 * sigma x y b)

/-- Differentiation commutes with the finite sample mean. -/
theorem hasDerivAt_mean {x : ℝ → S → ℝ} {dx : S → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => mean (x s)) (mean dx) t := by
  exact (HasDerivAt.fun_sum (fun i _ => hx i)).div_const _

/-- Derivative of the raw OLS slope when lag variation is nonzero. -/
theorem hasDerivAt_slope {x y : ℝ → S → ℝ} {dx dy : S → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t)
    (hss : centeredSumSquares (x t) ≠ 0) :
    HasDerivAt (fun s => slope (x s) (y s))
      (slopeDerivative (x t) (y t) dx dy) t := by
  have hmx := hasDerivAt_mean hx
  have hmy := hasDerivAt_mean hy
  have hxx : HasDerivAt (fun s => centeredSumSquares (x s))
      (sumSquaresDerivative (x t) dx) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((hx i).fun_sub hmx).fun_pow 2
  have hxy : HasDerivAt (fun s => centeredCrossProduct (x s) (y s))
      (crossProductDerivative (x t) (y t) dx dy) t := by
    exact HasDerivAt.fun_sum (fun i _ => ((hx i).fun_sub hmx).fun_mul ((hy i).fun_sub hmy))
  exact hxy.fun_div hxx hss

/-- Intercept and residual scale derivatives for any differentiable fitted slope path. -/
theorem fit_hasDerivAt {x y : ℝ → S → ℝ} {dx dy : S → ℝ}
    {b : ℝ → ℝ} {db t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t)
    (hb : HasDerivAt b db t)
    (hv : 0 < residualVariance (x t) (y t) (b t)) :
    HasDerivAt (fun s => intercept (x s) (y s) (b s))
        (interceptDerivative (x t) (y t) dx dy (b t) db) t ∧
    HasDerivAt (fun s => sigma (x s) (y s) (b s))
        (sigmaDerivative (x t) (y t) dx dy (b t) db) t := by
  have ha : HasDerivAt (fun s => intercept (x s) (y s) (b s))
      (interceptDerivative (x t) (y t) dx dy (b t) db) t :=
    (hasDerivAt_mean hy).fun_sub (hb.fun_mul (hasDerivAt_mean hx))
  have hr (i : S) : HasDerivAt (fun s => residual (x s) (y s) (b s) i)
      (residualDerivative (x t) (y t) dx dy (b t) db i) t :=
    ((hy i).fun_sub ha).fun_sub (hb.fun_mul (hx i))
  have hvar : HasDerivAt (fun s => residualVariance (x s) (y s) (b s))
      (varianceDerivative (x t) (y t) dx dy (b t) db) t := by
    apply HasDerivAt.div_const
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hr i).fun_pow 2
  exact ⟨ha, hvar.sqrt (ne_of_gt hv)⟩

/-- The raw slope clipped to the symmetric interval with radius `c`. -/
noncomputable def clippedSlope (c : ℝ) (x y : S → ℝ) : ℝ :=
  max (-c) (min c (slope x y))

/-- The derivative equals the raw derivative inside the cap and zero outside it. -/
noncomputable def clippedSlopeDerivative (c : ℝ) (x y dx dy : S → ℝ) : ℝ :=
  if -c < slope x y ∧ slope x y < c then slopeDerivative x y dx dy else 0

/-- Strict clipping branches have either the OLS derivative or zero derivative. -/
theorem clippedSlope_hasDerivAt {x y : ℝ → S → ℝ} {dx dy : S → ℝ} {t c : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t)
    (hss : centeredSumSquares (x t) ≠ 0) (hc : 0 < c)
    (hlo : slope (x t) (y t) ≠ -c) (hhi : slope (x t) (y t) ≠ c) :
    HasDerivAt (fun s => clippedSlope c (x s) (y s))
      (clippedSlopeDerivative c (x t) (y t) dx dy) t := by
  have hb := hasDerivAt_slope hx hy hss
  have hcont := hb.continuousAt
  by_cases hl : -c < slope (x t) (y t)
  · by_cases hh : slope (x t) (y t) < c
    · simp only [clippedSlopeDerivative, hl, hh, and_self, ↓reduceIte]
      apply hb.congr_of_eventuallyEq
      filter_upwards [hcont.eventually_const_lt hl, hcont.eventually_lt_const hh] with s hsl hsh
      simp only [clippedSlope, min_eq_right hsh.le, max_eq_right hsl.le]
    · have hh' : c < slope (x t) (y t) := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hhi)
      simp only [clippedSlopeDerivative, hh, and_false, ↓reduceIte]
      apply (hasDerivAt_const t c).congr_of_eventuallyEq
      filter_upwards [hcont.eventually_const_lt hh'] with s hs
      simp only [clippedSlope, min_eq_left hs.le, max_eq_right (show -c ≤ c by linarith)]
  · have hl' : slope (x t) (y t) < -c := lt_of_le_of_ne (le_of_not_gt hl) hlo
    simp only [clippedSlopeDerivative, hl, false_and, ↓reduceIte]
    apply (hasDerivAt_const t (-c)).congr_of_eventuallyEq
    filter_upwards [hcont.eventually_lt_const hl'] with s hs
    simp only [clippedSlope, min_eq_right (show slope (x s) (y s) ≤ c by linarith),
      max_eq_left hs.le]

/-- Combined derivatives for the smooth, unclipped least-squares fit. -/
theorem interior_hasDerivAt {x y : ℝ → S → ℝ} {dx dy : S → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t)
    (hss : centeredSumSquares (x t) ≠ 0)
    (hv : 0 < residualVariance (x t) (y t) (slope (x t) (y t))) :
    HasDerivAt (fun s => intercept (x s) (y s) (slope (x s) (y s)))
        (interceptDerivative (x t) (y t) dx dy (slope (x t) (y t))
          (slopeDerivative (x t) (y t) dx dy)) t ∧
    HasDerivAt (fun s => slope (x s) (y s))
        (slopeDerivative (x t) (y t) dx dy) t ∧
    HasDerivAt (fun s => sigma (x s) (y s) (slope (x s) (y s)))
        (sigmaDerivative (x t) (y t) dx dy (slope (x t) (y t))
          (slopeDerivative (x t) (y t) dx dy)) t := by
  have hb := hasDerivAt_slope hx hy hss
  obtain ⟨ha, hσ⟩ := fit_hasDerivAt hx hy hb hv
  exact ⟨ha, hb, hσ⟩

end MathEconLib.Examples.Econometrics.AR1Fit
