/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.Pricing.SingleParameter.IC

/-!
# Incentive compatibility and optimal choice

Universal IC selects a feasible maximizer of each type's payoff. Value-induced choice retains
tied actions, without imposing a priority among them, on the original type interval and menu.

## Main statements

* `hasUniversalIC_iff_mem_ofValue`: universal IC is selection from payoff-induced choice.
-/

public section

namespace MathEconLib.SingleParameterProblem

open Choice

universe u

variable {Action : Type u}

/-- Universal IC is equivalent to selecting a feasible payoff maximizer for every admissible type.
No finiteness, attainment, or tie-breaking assumption is added. -/
theorem hasUniversalIC_iff_mem_ofValue (P : SingleParameterProblem Action) (S : Set Action) :
    P.HasUniversalIC S ↔ ∀ v ∈ P.typeInterval,
      P.strategy v ∈ ChoiceFunction.ofValue (P.payoff v) S := by
  simp only [ChoiceFunction.mem_ofValue]
  constructor
  · intro h v hv
    exact ⟨h.strategyInS v hv, h.universalIC v hv⟩
  · intro h
    exact ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩

end MathEconLib.SingleParameterProblem
