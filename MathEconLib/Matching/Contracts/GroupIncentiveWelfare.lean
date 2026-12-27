/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.GroupStrategyProofness
public import MathEconLib.Welfare.CoalitionPreferences

/-!
# Weak Pareto efficiency of reachable contracts outcomes

The grand coalition can submit any admissible profile. Weak group strategy-proofness therefore
rules out a unanimous strict gain at any outcome in the image of the report domain. Comparisons
use the original seller orders. For a feasible mechanism, each compared assignment is unique.

## Main statement

* `ProposerMechanism.WeakGroupStrategyProofOn.isWeaklyParetoEfficient_outcome_image`
  establishes weak Pareto efficiency on the set of reachable outcomes.
-/

@[expose] public section

namespace MathEconLib.Matching.ProposerMechanism

open Preferences Welfare

variable {B S X : Type*} {Φ : ProposerMechanism B S X}
  {D : Set (SellerPreferenceProfile Φ.seller)}

/-- With a nonempty seller population, weak group strategy-proofness rules out unanimous strict
improvement at every outcome reachable from an admissible report profile. -/
theorem WeakGroupStrategyProofOn.isWeaklyParetoEfficient_outcome_image [Nonempty S]
    (h : Φ.WeakGroupStrategyProofOn D) {P : SellerPreferenceProfile Φ.seller} (hP : P ∈ D) :
    IsWeaklyParetoEfficient
      (coalitionPreferences (Set.univ : Set S) (fun s ↦ Preference.ofPreorder (P s).toPreorder)
        (fun s A ↦ Market.sellerAssignment Φ.seller A s)) (Φ.outcome '' D) (Φ.outcome P) := by
  refine (isWeaklyParetoEfficient_iff _ _ _).mpr ⟨⟨P, hP, rfl⟩, ?_⟩
  rintro _ ⟨P', hP', rfl⟩ hstrict
  have hgain := (unanimousStrictImprovement_coalitionPreferences_iff _ _ _ _ _).mp hstrict
  refine h P hP Set.univ Set.univ_nonempty P' hP' (by simp) ?_
  intro s hs
  exact ((P s).toPreorder.lt_iff_le_not_ge _ _).mpr (hgain s hs)

end MathEconLib.Matching.ProposerMechanism
