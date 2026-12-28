/-
Copyright (c) 2026 Bo Cowgill, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Scott Duke Kominers
-/
module

import MathEconLib.Matching
import MathEconLibExamples.Matching.UnbalancedMarriage

/-!
# Preferences and welfare in a marriage market

The abstract checks use the public matching API on both sides of the market. An example
with three men and two women distinguishes a Pareto improvement for the men from a
strict improvement for every man and checks both ways a man can be indifferent.
-/

open MathEconLib.Choice MathEconLib.Matching MathEconLib.Welfare

variable {M W : Type*} (mkt : MarriageMarket M W)

example (m : M) :
    mkt.completeMatchingPreferenceM m = (mkt.preferenceM m).comap (fun μ ↦ μ m) := rfl

example (m : M) : (mkt.completeMatchingPreferenceM m).toPreference = mkt.matchingPreferenceM m :=
  rfl

example (m : M) : Std.Total (mkt.matchingPreferenceM m).le := inferInstance

example (m : M) (μ ν : M ≃. W) :
    (mkt.matchingPreferenceM m).le μ ν ↔ mkt.leM m (μ m) (ν m) :=
  mkt.matchingPreferenceM_le m μ ν

example (m : M) (μ ν : M ≃. W) :
    AntisymmRel (mkt.matchingPreferenceM m).le μ ν ↔ μ m = ν m :=
  mkt.matchingPreferenceM_antisymmRel_iff m μ ν

-- A finite menu suffices even if the market has infinitely many participants.
example (m : M) {F : Set (M ≃. W)} (hf : F.Finite) (hne : F.Nonempty) :
    (maximizers (mkt.matchingPreferenceM m) F).Nonempty :=
  maximizers_nonempty_of_finite (mkt.completeMatchingPreferenceM m) hf hne

example (μ ν : M ≃. W) :
    (unanimousPreference mkt.matchingPreferenceM).le μ ν ↔ mkt.MenWeaklyPrefer ν μ :=
  mkt.unanimousPreference_matchingPreferenceM_le_iff μ ν

example (w : W) (μ ν : M ≃. W) :
    (mkt.symm.matchingPreferenceM w).lt μ.symm ν.symm ↔ mkt.ltW w (μ.symm w) (ν.symm w) :=
  mkt.symm.matchingPreferenceM_lt w μ.symm ν.symm

example (w : W) (μ ν : M ≃. W) :
    AntisymmRel (mkt.symm.matchingPreferenceM w).le μ.symm ν.symm ↔ μ.symm w = ν.symm w :=
  mkt.symm.matchingPreferenceM_antisymmRel_iff w μ.symm ν.symm

example (μ : M ≃. W) :
    IsWeaklyParetoEfficient mkt.matchingPreferenceM {ν | mkt.IndividuallyRationalW ν} μ ↔
      mkt.IndividuallyRationalW μ ∧
        ∀ ν, mkt.IndividuallyRationalW ν → ¬ ∀ m, mkt.ltM m (μ m) (ν m) :=
  mkt.isWeaklyParetoEfficient_matchingPreferenceM_iff _ _

example (μ : M ≃. W) :
    mkt.IsManOptimal μ ↔
      μ ∈ maximizers (unanimousPreference mkt.matchingPreferenceM) {ν | mkt.IsStableMatching ν} :=
  mkt.isManOptimal_iff_mem_maximizers μ

example {μ : M ≃. W} (hμ : mkt.IsManOptimal μ) :
    IsParetoEfficient mkt.matchingPreferenceM {ν | mkt.IsStableMatching ν} μ :=
  hμ.isParetoEfficient_among_stable

open MathEconLibExamples.Matching.UnbalancedMarriage

-- Man 2 remains single in two distinct stable matchings.
example : crossed ≠ diagonal ∧ crossed 2 = none ∧
    AntisymmRel (market.matchingPreferenceM 2).le crossed diagonal :=
  ⟨fun h ↦ outcomes_ne (MarriageMarket.StableMatching.ext market h), rfl,
    (market.matchingPreferenceM_antisymmRel_iff 2 crossed diagonal).mpr rfl⟩

-- Men 0 and 1 gain from switching to the diagonal. Man 2's indifference matters.
example : ParetoImprovement market.matchingPreferenceM crossed diagonal ∧
    ¬ UnanimousStrictImprovement market.matchingPreferenceM crossed diagonal := by
  refine ⟨⟨?_, 0, ?_⟩, ?_⟩
  · rw [market.unanimousPreference_matchingPreferenceM_le_iff]
    exact (MarriageMarket.StableMatching.le_iff_menWeaklyPrefer market).mp womenBest_le_menBest
  · rw [market.matchingPreferenceM_lt]
    change manRank 0 (crossed 0) < manRank 0 (diagonal 0)
    decide
  · intro h
    have tie := (market.matchingPreferenceM_antisymmRel_iff 2 crossed diagonal).mpr rfl
    exact (h 2).2 tie.2

-- Man 1 stays matched to woman 1 when man 2 pairs with woman 0.
example : diagonal 1 = some 1 ∧
    AntisymmRel (market.matchingPreferenceM 1).le diagonal withThirdMan :=
  ⟨rfl, (market.matchingPreferenceM_antisymmRel_iff 1 diagonal withThirdMan).mpr rfl⟩

-- Man 2 is single in the diagonal matching and prefers his partner in withThirdMan.
example : (market.matchingPreferenceM 2).lt diagonal withThirdMan := by
  rw [market.matchingPreferenceM_lt]
  change manRank 2 (diagonal 2) < manRank 2 (withThirdMan 2)
  decide

-- Woman 0 strictly prefers her original partner to man 2.
example : (market.symm.matchingPreferenceM 0).lt withThirdMan.symm diagonal.symm := by
  rw [market.symm.matchingPreferenceM_lt]
  change womanRank 0 (withThirdMan.symm 0) < womanRank 0 (diagonal.symm 0)
  decide
