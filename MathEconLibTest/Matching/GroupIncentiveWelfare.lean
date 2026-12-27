/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching
import MathEconLibExamples.Matching.WeakGroupStrategyProofness

/-!
# Reachable welfare in the two-seller availability mechanism

The outcome at the truthful profile is weakly Pareto efficient among reachable outcomes. The
reachable deviation improves the beneficiary's assignment and leaves the helper's assignment
unchanged, so weak efficiency coexists with a Pareto improvement.
-/

namespace MathEconLibTest.Matching.GroupIncentiveWelfare

open MathEconLib.Matching MathEconLib.Preferences MathEconLib.Welfare
open MathEconLibExamples.Matching.WeakGroupStrategyProofness

example {B S X : Type*} [Nonempty S] {Φ : ProposerMechanism B S X}
    {D : Set (SellerPreferenceProfile Φ.seller)} {P : SellerPreferenceProfile Φ.seller}
    (h : Φ.WeakGroupStrategyProofOn D) (hP : P ∈ D) :
    IsWeaklyParetoEfficient
      (coalitionPreferences (Set.univ : Set S) (fun s ↦ Preference.ofPreorder (P s).toPreorder)
        (fun s A ↦ Market.sellerAssignment Φ.seller A s)) (Φ.outcome '' D) (Φ.outcome P) :=
  h.isWeaklyParetoEfficient_outcome_image hP

private noncomputable def truthfulPreferences :
    ↥(Set.univ : Set Bool) → Preference (Set Contract) :=
  coalitionPreferences Set.univ (fun s ↦ Preference.ofPreorder (truthful s).toPreorder)
    (fun s A ↦ Market.sellerAssignment mechanism.seller A s)

example :
    IsWeaklyParetoEfficient truthfulPreferences (mechanism.outcome '' Set.univ)
      (mechanism.outcome truthful) :=
  weakGroupStrategyProofOn_univ.isWeaklyParetoEfficient_outcome_image (P := truthful) trivial

example : mechanism.outcome deviation ∈ mechanism.outcome '' (Set.univ :
    Set (SellerPreferenceProfile mechanism.seller)) ∧
    ParetoImprovement truthfulPreferences (mechanism.outcome truthful)
      (mechanism.outcome deviation) := by
  refine ⟨⟨deviation, trivial, rfl⟩, ?_⟩
  apply (paretoImprovement_coalitionPreferences_iff _ _ _ _ _).mpr
  exact ⟨fun s _ ↦ deviation_weakly_improves s, beneficiary, trivial,
    ((truthful beneficiary).toPreorder.lt_iff_le_not_ge _ _).mp
      deviation_strictly_improves_beneficiary⟩

end MathEconLibTest.Matching.GroupIncentiveWelfare
