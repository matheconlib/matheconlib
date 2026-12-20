/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for buyer-offer choice and IC

Optimality compares the selected offer with staying out and every feasible price, including
prices no type chooses. The final example distinguishes this from deviations to another
type's offer.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} {a b : ℝ} {σ : ℝ → Offer} {menu : Set ℝ}

example (v : ℝ) (o : Offer) : IsBestResponse costLaw menu v o ↔
    o ∈ Choice.ChoiceFunction.ofValue (profit costLaw v) (Offer.allowed menu) :=
  isBestResponse_iff_mem_ofValue v o

example (p : ℝ) :
    (offerProblem costLaw a b σ).allocation (some p) = cdf (costLaw : Measure ℝ) p := rfl

example (p : ℝ) :
    (offerProblem costLaw a b σ).payment (some p) = p * cdf (costLaw : Measure ℝ) p := rfl

example : (offerProblem costLaw a b σ).payment none = 0 := rfl

example : (offerProblem costLaw a b σ).allocation none = 0 := rfl

example (v : ℝ) (o : Offer) : (offerProblem costLaw a b σ).payoff v o = profit costLaw v o :=
  offerProblem_payoff v o

example : (offerProblem costLaw a b σ).HasUniversalIC (Offer.allowed menu) ↔
    ∀ v ∈ Icc a b, IsBestResponse costLaw menu v (σ v) :=
  offerProblem_hasUniversalIC_iff

example (h : ∀ v ∈ Icc a b, IsBestResponse costLaw menu v (σ v)) :
    MonotoneOn (offerProblem costLaw a b σ).q (Icc a b) :=
  offerProblem_q_monotoneOn h

/-- Every type stays out. Misreporting has no effect, but the buyer of value 1 would profit by
offering zero to a seller of certain cost zero, who accepts at equality. -/
example :
    let D : ValueDistribution := ⟨Measure.dirac 0, inferInstance⟩
    let P := offerProblem D 0 1 (fun _ ↦ none)
    P.HasTypeDeviationIC ∧ ¬ P.HasUniversalIC (Offer.allowed {0}) := by
  intro D P
  refine ⟨⟨fun _ _ _ _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  have hopt := offerProblem_hasUniversalIC_iff.mp h 1 (right_mem_Icc.mpr zero_le_one)
  have hle := hopt.profit_some_le (mem_singleton (0 : ℝ))
  have hc : cdf (D : Measure ℝ) 0 = 1 := by
    change cdf (Measure.dirac (0 : ℝ)) 0 = 1
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  exact (zero_lt_one : (0 : ℝ) < 1).not_ge (by simpa [hc] using hle)
