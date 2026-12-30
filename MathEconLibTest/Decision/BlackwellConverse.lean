/-
Copyright (c) 2026 FinanceLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FinanceLib contributors
-/
module

public import MathEconLib.Decision.BlackwellConverse

/-!
# Full support is essential for statewise recovery
-/

public section

open MathEconLib.Probability

namespace MathEconLib.Decision.Tests

/-- At a point prior, a constant observation matches full revelation for every decision
problem on the binary alphabet, despite the absence of a statewise garbling. -/
theorem pointPriorCounterexample :
    (∀ u : Bool → Bool → ℝ,
      decisionValue (FinDist.pure false) FinDist.pure u ≤
        decisionValue (FinDist.pure false) (fun _ ↦ FinDist.pure ()) u) ∧
    ¬ ∃ M : Unit → FinDist Bool, ∀ θ : Bool, (FinDist.pure ()).finMixture M = FinDist.pure θ := by
  constructor
  · apply (decisionValue_le_iff_exists_garbling_on_support _ _ _).mpr
    refine ⟨fun _ ↦ FinDist.pure false, ?_⟩
    rintro (_ | _) h
    · exact FinDist.finMixture_pure_left _ _
    · simp at h
  · rintro ⟨M, hM⟩
    have he := (hM false).symm.trans (hM true)
    have h := congrArg (fun d : FinDist Bool ↦ d.pmf true) he
    simp at h

end MathEconLib.Decision.Tests
