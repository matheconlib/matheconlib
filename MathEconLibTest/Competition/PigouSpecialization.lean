/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Competition.FirmSupport
import MathEconLib.Competition.Pigou

/-! The scalar Pigouvian rule as a client of the vector supporting-price theorem. -/

open Finset Set MathEconLib.Competition

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Competition.PigouSpecialization

/-- The scalar tax response implements profit maximization on each firm's attainable outputs. -/
theorem tax_response_iff_profitMaximizers {I : Type*} {P : Pigou.Problem I} (τ : ℝ) (e : I → ℝ) :
    P.IsTaxResponse τ e ↔ ∀ i, 0 ≤ e i ∧ (P.benefit i (e i), e i) ∈
      MathEconLib.Firm.profitMaximizers (SupportingPrice.netOutputPrice (Pigou.charge τ))
        ((fun x ↦ (P.benefit i x, x)) '' Ici 0) :=
  P.toProblem.isPriceResponse_iff_profitMaximizers (Pigou.charge τ) e

/-- Recover the original scalar rule, including a candidate with zero total emissions. -/
theorem original_pigou_rule {I : Type*} [Fintype I] {P : Pigou.Problem I} {e : I → ℝ}
    (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hd : DifferentiableWithinAt ℝ P.damage (Ici 0) (∑ i, e i))
    (h : P.IsTaxResponse (derivWithin P.damage (Ici 0) (∑ i, e i)) e) :
    e ∈ P.welfareMaximizers := by
  have htotal : 0 ≤ ∑ i, e i := sum_nonneg fun i _ ↦ h.mem_feasible i
  apply SupportingPrice.Problem.mem_welfareMaximizers_of_isPriceResponse (P := P.toProblem)
    (S := Ici 0) h
  · intro b hb
    change 0 ≤ ∑ i, b i
    exact sum_nonneg fun i _ ↦ hb i
  · exact Pigou.Problem.supportsDamageAt_of_hasDerivWithinAt hD htotal hd.hasDerivWithinAt

#print axioms original_pigou_rule

end MathEconLibTest.Competition.PigouSpecialization
