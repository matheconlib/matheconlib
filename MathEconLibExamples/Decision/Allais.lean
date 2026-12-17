/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.ExpectedUtility
import Mathlib.Tactic.NormNum

/-!
# The Allais preference reversal

Prizes `0`, `1`, and `2` pay 4,000 dollars, 3,000 dollars, and zero respectively.
In the second choice, the left lottery pays 4,000 dollars with probability `4/5` and zero
otherwise. The right lottery pays 3,000 dollars for sure. The first choice mixes each
second-choice lottery with the zero prize, giving weight `1/4` to the original lottery.

A ranking that switches from the left lottery in the first choice to the right lottery in
the second cannot have an expected-utility representation. The example constructs a complete
preference with these rankings.

## References

Martin J. Osborne and Ariel Rubinstein (2023), *Models in Microeconomic Theory*,
Section 3.4. [Chapter DOI](https://doi.org/10.11647/obp.0361.03).
-/

@[expose] public section

open MathEconLib.Decision MathEconLib.Preferences MathEconLib.Probability

namespace MathEconLib.Decision.AllaisExamples

/-- The left lottery in the second choice pays 4,000 dollars with probability `4/5`. -/
noncomputable def left₂ : FinDist (Fin 3) :=
  FinDist.mixture ⟨4 / 5, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 2)

/-- The right lottery in the second choice pays 3,000 dollars for sure. -/
noncomputable def right₂ : FinDist (Fin 3) :=
  FinDist.pure 1

/-- Give a lottery weight `1/4` and the zero prize the remaining weight. -/
noncomputable def commonMix (p : FinDist (Fin 3)) : FinDist (Fin 3) :=
  FinDist.mixture ⟨1 / 4, by norm_num, by norm_num⟩ p (FinDist.pure 2)

/-- The left lottery in the first choice pays 4,000 dollars with probability `1/5`. -/
noncomputable def left₁ : FinDist (Fin 3) :=
  commonMix left₂

/-- The right lottery in the first choice pays 3,000 dollars with probability `1/4`. -/
noncomputable def right₁ : FinDist (Fin 3) :=
  commonMix right₂

private theorem not_hasExpectedUtilityRepresentation_of_mixture_reversal
    {Z : Type*} [Fintype Z] {R : Preference (FinDist Z)} {p q r : FinDist Z}
    {t : unitInterval} (ht : 0 < (t : ℝ)) (hpq : p ≺[R] q)
    (hrev : FinDist.mixture t q r ≺[R] FinDist.mixture t p r) :
    ¬ HasExpectedUtilityRepresentation R := by
  intro h
  have hi := h.isMixtureIndependent.isMixtureIndependentOn Set.univ Set.univ
  have hpqmix := (hi.lt_iff hi (Set.mem_univ q) (Set.mem_univ p) r ht).1 hpq
  exact R.lt_asymm hpqmix hrev

/-- Preferring the left lottery in the first choice and the right lottery in the second rules out
an expected-utility representation. -/
theorem not_hasExpectedUtilityRepresentation {R : Preference (FinDist (Fin 3))}
    (h₁ : right₁ ≺[R] left₁) (h₂ : left₂ ≺[R] right₂) :
    ¬ HasExpectedUtilityRepresentation R :=
  not_hasExpectedUtilityRepresentation_of_mixture_reversal
    (t := ⟨1 / 4, by norm_num, by norm_num⟩) (r := FinDist.pure 2) (by norm_num) h₂ h₁

/-- Give the high prize score `1` and the middle prize score `1/2`. Add a bonus of `3/8` to
the expected score when a positive prize is guaranteed. -/
noncomputable def certaintyScore (p : FinDist (Fin 3)) : ℝ :=
  p.pmf 0 + p.pmf 1 / 2 + if p.pmf 2 = 0 then 3 / 8 else 0

/-- The certainty bonus gives a complete preference with the Allais reversal. -/
noncomputable def certaintyPreference : CompletePreference (FinDist (Fin 3)) :=
  CompletePreference.ofUtility certaintyScore

/-- The certainty-bonus preference makes the two reversed choices and has no expected-utility
representation. -/
theorem certaintyPreference_not_hasExpectedUtilityRepresentation :
    ¬ HasExpectedUtilityRepresentation certaintyPreference.toPreference := by
  apply not_hasExpectedUtilityRepresentation
  all_goals
    change _ ≺[Preference.ofUtility certaintyScore] _
    rw [Preference.ofUtility_lt_iff]
    norm_num [certaintyScore, left₁, right₁, left₂, right₂, commonMix,
      ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]

end MathEconLib.Decision.AllaisExamples
