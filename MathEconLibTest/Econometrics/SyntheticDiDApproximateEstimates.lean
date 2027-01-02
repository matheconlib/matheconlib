/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.ApproximateEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A two-axis certificate with tied synthetic DiD fits

Both donors have zero pretreatment outcomes. The treated pretreatment outcomes are zero and one,
as are the donors' post outcomes. Both free intercepts absorb the mean of their targets.
The fitted weights can vary on each axis, and the contrast can take either sign.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.SyntheticDiD

namespace SyntheticDiDApproximateEstimatesTest

private def value (i : Bool) : ℝ := if i then 1 else 0

private def panel : Panel Bool Unit Bool Unit
  | .inl _, .inl _ => 0
  | .inl c, .inr _ => value c
  | .inr _, .inl b => value b
  | .inr _, .inr _ => 1

private noncomputable def point : FinDist Unit := FinDist.pure ()

private theorem flat_fit (w : FinDist Bool) :
    IsFit (fun (_ : Bool) (_ : Bool) ↦ 0) value 0 w (1 / 2) := by
  intro v a
  norm_num [loss, FinDist.expect_const, Fintype.sum_bool, value]
  nlinarith [sq_nonneg (a - 1 / 2)]

private theorem endpoint (i : Bool) :
    1 - value i - value i ∈ estimates point point panel 0 0 := by
  refine ⟨FinDist.pure i, FinDist.pure i, 1 / 2, 1 / 2, ?_, ?_, ?_⟩
  · simpa only [unitFit, panel, point, FinDist.expect_pure] using flat_fit (FinDist.pure i)
  · simpa only [timeFit, panel, point, FinDist.expect_pure] using flat_fit (FinDist.pure i)
  · simp [contrast, panel, point, FinDist.expect_pure]

private noncomputable def constantBounds (w : FinDist Bool) (l u : ℝ) : FitCertificate Bool :=
  ⟨w, w, l, u, 0, 0, le_rfl, le_rfl⟩

-- Every pair of reports certifies the enclosing interval. Both endpoints arise from exact fits.
example (ω₀ l₀ : FinDist Bool) :
    estimates point point panel 0 0 ⊆ Set.Icc (-1) 1 ∧
      -1 ∈ estimates point point panel 0 0 ∧ 1 ∈ estimates point point panel 0 0 := by
  refine ⟨?_, by simpa [value] using endpoint true, by simpa [value] using endpoint false⟩
  refine estimates_subset_Icc_of_certificates point point panel le_rfl le_rfl ω₀ l₀
    (fun c ↦ -value c) (fun c ↦ 1 - value c)
    (fun c ↦ constantBounds l₀ (-value c) (1 - value c)) (constantBounds ω₀ (-1) 1) ?_ ?_
  · intro c
    cases c <;> norm_num [FitCertificate.Certifies, constantBounds, cellPayoff, point, panel,
      FinDist.expect_pure, value, Bool.forall_bool]
  · norm_num [FitCertificate.Certifies, constantBounds, value, Bool.forall_bool]

end SyntheticDiDApproximateEstimatesTest
