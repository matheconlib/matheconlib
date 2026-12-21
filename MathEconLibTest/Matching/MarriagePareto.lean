/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Matching
import MathEconLibExamples.Matching.UnbalancedMarriage

/-! The matching adapter retains outside options and the argument order of the marriage API. -/

open MathEconLib.Choice MathEconLib.Matching MathEconLib.Welfare

variable {M W : Type*} (mkt : MarriageMarket M W)

example (m : M) : (mkt.completeMatchingPreferenceM m).toPreference = mkt.matchingPreferenceM m :=
  rfl

example (m : M) : Std.Total (mkt.matchingPreferenceM m).le := inferInstance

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

example (μ : M ≃. W) :
    IsWeaklyParetoEfficient mkt.matchingPreferenceM {ν | mkt.IndividuallyRationalW ν} μ ↔
      mkt.IndividuallyRationalW μ ∧
        ∀ ν, mkt.IndividuallyRationalW ν → ¬ ∀ m, mkt.ltM m (μ m) (ν m) :=
  mkt.isWeaklyParetoEfficient_matchingPreferenceM_iff _ _

example [Finite M] [Finite W] [Nonempty M] {μ : M ≃. W} (hμ : mkt.IsManOptimal μ) :
    IsWeaklyParetoEfficient mkt.matchingPreferenceM {ν | mkt.IndividuallyRationalW ν} μ :=
  MarriageMarket.IsManOptimal.isWeaklyParetoEfficient_among_individuallyRationalW mkt hμ

example [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] [Nonempty M] :
    IsWeaklyParetoEfficient mkt.matchingPreferenceM {ν | mkt.IndividuallyRationalW ν}
      mkt.galeShapleyComputable :=
  mkt.isWeaklyParetoEfficient_galeShapleyComputable_among_individuallyRationalW

example (μ : M ≃. W) :
    mkt.IsManOptimal μ ↔
      μ ∈ maximizers (unanimousPreference mkt.matchingPreferenceM) {ν | mkt.IsStableMatching ν} :=
  mkt.isManOptimal_iff_mem_maximizers μ

example {μ : M ≃. W} (hμ : mkt.IsManOptimal μ) :
    IsParetoEfficient mkt.matchingPreferenceM {ν | mkt.IsStableMatching ν} μ :=
  hμ.isParetoEfficient_among_stable

open MathEconLibExamples.Matching.UnbalancedMarriage

-- Man 2 is single in the diagonal matching and prefers his partner in withThirdMan.
example : (market.matchingPreferenceM 2).lt diagonal withThirdMan := by
  rw [market.matchingPreferenceM_lt]
  change manRank 2 (diagonal 2) < manRank 2 (withThirdMan 2)
  decide
