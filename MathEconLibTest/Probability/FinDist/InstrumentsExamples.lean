/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Econometrics.PricingErrors
import Mathlib.Tactic.NormNum

/-!
# Regression tests for finite instruments

Coarsening the binary pricing signal to a constant strictly lowers the maximum. The
four-state example also tests cancellation within each positive-probability cell.
-/

open MathEconLib.Probability MathEconLib.Examples.PricingErrors

namespace MathEconLibTest.Probability.InstrumentsExamples

example : law.expect (fun ω ↦ discount ω * gross ω) = 1 ∧
    law.probEvent {ω | signal ω = 2} = 0 ∧
    IsGreatest {r : ℝ | ∃ z : Fin 3 → ℝ, (∀ i, |z i| ≤ 1) ∧
      |law.expect (fun ω ↦ z (signal ω) * residual ω)| = r} (1 / 2) :=
  ⟨unconditional, unused, maximum⟩

example :
    let r := fun _ : Fin 3 ↦ ()
    (∑ j, |law.probEvent {ω | r (signal ω) = j} *
      (law.conditionalOnOrSelf {ω | r (signal ω) = j}).expect residual|) <
      ∑ i, |law.probEvent {ω | signal ω = i} *
        (law.conditionalOnOrSelf {ω | signal ω = i}).expect residual| := by
  let r := fun _ : Fin 3 ↦ ()
  refine lt_of_le_of_ne (law.sum_abs_cell_le_of_comp signal r residual) ?_
  intro h
  have hh := (law.sum_abs_cell_eq_of_comp_iff signal r residual).mp h 0 1 rfl
  dsimp only at hh
  rw [contribution, contribution] at hh
  norm_num at hh

example : (∀ z : Fin 2 → ℝ, FinDist.uniform.expect (fun ω ↦ z (coarse ω) * error ω) = 0) ∧
    (∀ ω, |error ω| = 1) ∧ FinDist.uniform.expect (fun ω ↦ error ω * error ω) = 1 :=
  ⟨coarse_zero, fine_detects⟩

end MathEconLibTest.Probability.InstrumentsExamples
