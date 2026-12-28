/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Tilted variance update identity through the public import

Compile-time pins for `MathEconLib.Probability.TiltedVarianceUpdate`, reached only through the
public root `MathEconLib`, and the load-bearing falsifier: appending a point can lower the
variance, so the log-partition ratio need not be convex.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.TiltedVariance

section Pins

variable {ι : Type} [Fintype ι] (w y : ι → ℝ) (a c : ℝ)

example (hS : wMass w ≠ 0) (hSa : wMass w + a ≠ 0) :
    wVar (appendW w a) (appendY y c) - wVar w y =
      appendShare w a * ((1 - appendShare w a) * (wMean w y - c) ^ 2 - wVar w y) :=
  wVar_append_sub_wVar w y a c hS hSa

example (hS : wMass w ≠ 0) (hSa : wMass w + a ≠ 0) :
    wMass w ^ 2 * (wMass w + a) ^ 2 * (wVar (appendW w a) (appendY y c) - wVar w y) =
      a * ((2 * wMass w + a) * (∑ i, w i * (y i - c)) ^ 2 -
        wMass w * (wMass w + a) * ∑ i, w i * (y i - c) ^ 2) :=
  wVar_append_sub_wVar_numerator w y a c hS hSa

example (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (appendLogRatio w y a c) ↔ ∀ t, 0 ≤ appendCurvature w y a c t :=
  convexOn_appendLogRatio_iff y c hw hS ha

example (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w) (t : ℝ) :
    HasDerivAt (fun s ↦ wMean (tiltW w y s) y) (wVar (tiltW w y t) y) t :=
  hasDerivAt_tiltMean y hw hS t

end Pins

section Falsifier

/-- The donor's sharp example: `0, 10` then `11`, variance `25 → 74/3`. -/
example : wVar (appendW twoUnit 1) (appendY zeroTen 11) < wVar twoUnit zeroTen :=
  wVar_append_lt_example

example : appendCurvature twoUnit zeroTen 1 11 0 = -1 / 3 := appendCurvature_example_zero

example : ¬ ConvexOn ℝ Set.univ (appendLogRatio twoUnit zeroTen 1 11) :=
  not_convexOn_appendLogRatio_example

end Falsifier

section FinDistBridge
variable {α : Type*} [Fintype α] (d : FinDist α) (y : α → ℝ)

example : wMean d.pmf y = d.expect y := wMean_pmf d y

example : wVar d.pmf y = d.expect (fun i ↦ y i ^ 2) - (d.expect y) ^ 2 :=
  wVar_pmf d y

example (t : ℝ) :
    HasDerivAt (logPart d.pmf y) (wMean (tiltW d.pmf y t) y) t :=
  hasDerivAt_logPart_pmf d y t

end FinDistBridge
