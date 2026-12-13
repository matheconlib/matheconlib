/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.MixedLogitPriceCut
import Mathlib.Tactic.NormNum

/-!
# Client checks for the mixed-logit price-cut criterion

Exercise all five diagnostic outcomes using exact market shares. An empty cell
fails input validation before any ratio is evaluated. The last two examples
differ solely in whether the boundary is attainable.
-/

-- Anonymous checks do not add public declarations.
set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.DemandInversion
open MathEconLib.Examples.Econometrics.DemandInversion.PriceCutExample

namespace MixedLogitPriceCutChecks

example {K : Type*} [Fintype K] [Nonempty K] {s t : K → ℝ} {r : ℝ}
    (hs : ∀ k, 0 < s k) (hr : 1 < r) :
    HasPriceCutFit s t r ↔
      (∀ k, s k < r * t k ∧ t k < s k) ∧
        (rivalLoss s t r < 1 - (∑ k, s k) ∨
          (rivalLoss s t r = 1 - (∑ k, s k) ∧ ∀ i j, t i / s i = t j / s j)) :=
  hasPriceCutFit_iff_rivalLoss hs hr

example : diagnosePriceCut before (fun k ↦ if k then 0 else 1 / 4) 3 = .invalidInput := by
  norm_num [diagnosePriceCut, before, Fintype.sum_bool, Bool.forall_bool]

-- A nonpositive denominator would arise for one rival at this multiplier.
example : diagnosePriceCut before uneven (8 / 5) = .rivalFailure := by
  norm_num [diagnosePriceCut, before, uneven, Fintype.sum_bool, Bool.forall_bool]

-- A rival that gains customers also fails the strict comparison.
example : diagnosePriceCut before (fun k ↦ if k then 9 / 20 else 1 / 4) 3 = .rivalFailure := by
  norm_num [diagnosePriceCut, before, Fintype.sum_bool, Bool.forall_bool]

example : diagnosePriceCut before uneven 3 = .excessLoss := by
  norm_num [diagnosePriceCut, before, uneven, Fintype.sum_bool, Bool.forall_bool]

example : diagnosePriceCut before evenLoss 3 = .fits := by
  norm_num [diagnosePriceCut, before, evenLoss, Fintype.sum_bool, Bool.forall_bool]

example : diagnosePriceCut before evenLoss (8 / 3) = .fits := by
  norm_num [diagnosePriceCut, before, evenLoss, Fintype.sum_bool, Bool.forall_bool]

-- At r = 3 the two loss terms are 1 / 5 and 1 / 10. They sum to the initial
-- focal share 3 / 10 but the two retention ratios are 1 / 2 and 3 / 4.
example : diagnosePriceCut (fun k : Bool ↦ if k then 1 / 5 else 1 / 2)
    (fun k ↦ if k then 1 / 10 else 3 / 8) 3 = .excludedEndpoint := by
  norm_num [diagnosePriceCut, Fintype.sum_bool, Bool.forall_bool]

end MixedLogitPriceCutChecks
