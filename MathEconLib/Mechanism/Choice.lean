/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.Mechanism.Core.SolutionConcepts

/-!
# Welfare efficiency and optimal choice

The efficiency predicate is value-induced choice from total value over all outcomes.
Value-induced choice permits distinct tied outcomes. Welfare excludes transfers, as in
`QuasilinearEnvironment.totalValue`; this bridge adds no incentive or participation condition.

## Main statements

* `isEfficient_iff_mem_ofValue`: efficiency is selection from total-value-induced choice.
-/

public section

namespace MathEconLib.Mechanism.DirectMechanism

open Choice

universe uI uT uO

variable {I : Type uI} {T : I → Type uT} {O : Type uO}

/-- Efficiency selects a total-value maximizer at each truthful type profile, allowing ties.
All outcomes are feasible in the `IsEfficient` definition. -/
theorem isEfficient_iff_mem_ofValue [Fintype I]
    (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    IsEfficient E M ↔ ∀ θ,
      M.outcome θ ∈ ChoiceFunction.ofValue (E.totalValue θ) Set.univ := by
  simp only [IsEfficient, ChoiceFunction.mem_ofValue, Set.mem_univ, true_and]

end MathEconLib.Mechanism.DirectMechanism
