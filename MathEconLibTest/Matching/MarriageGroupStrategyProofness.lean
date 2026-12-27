/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Matching
import MathEconLib.Welfare

/-! # Public contracts for weak group strategy-proofness in classical marriage markets -/

open MathEconLib.Matching MathEconLib.Mechanism MathEconLib.Welfare

variable {M W : Type*} {mkt reported : MarriageMarket M W} {S : Set M}

example [Finite M] [Finite W] {μ ν : M ≃. W}
    (hμ : mkt.IsManOptimal μ) (hν : reported.IsStableMatching ν)
    (hS : S.Nonempty) (hW : reported.prefW = mkt.prefW)
    (hM : ∀ m ∉ S, reported.prefM m = mkt.prefM m) :
    ¬ ∀ m ∈ S, mkt.ltM m (μ m) (ν m) :=
  hμ.not_forall_ltM_of_reported_stable hν hS hW hM

example [Finite M] [Finite W] {μ ν : M ≃. W}
    (hμ : mkt.IsManOptimal μ) (hν : reported.IsStableMatching ν)
    (hS : S.Nonempty) (hW : reported.prefW = mkt.prefW)
    (hM : ∀ m ∉ S, reported.prefM m = mkt.prefM m) :
    ¬ UnanimousStrictImprovement (S.domRestrict mkt.matchingPreferenceM) μ ν := by
  simpa only [unanimousStrictImprovement_domRestrict_iff, mkt.matchingPreferenceM_lt] using
    hμ.not_forall_ltM_of_reported_stable hν hS hW hM

example [Fintype M] [Fintype W] (hS : S.Nonempty) (hW : reported.prefW = mkt.prefW)
    (hM : ∀ m ∉ S, reported.prefM m = mkt.prefM m) :
    ¬ ∀ m ∈ S, mkt.ltM m (mkt.galeShapley m) (reported.galeShapley m) :=
  MarriageMarket.not_forall_ltM_galeShapley_report hS hW hM

example [Fintype M] [Fintype W] (D : Set (M → LinearOrder (Option W))) :
    WeakGroupStrategyProofOn D
      (fun P m ↦ (MarriageMarket.mk P mkt.prefW).galeShapley m)
      (fun P m ↦ (P m).toPreorder) :=
  mkt.weakGroupStrategyProofOn_galeShapley D

example [Fintype M] [Fintype W] {D : Set (M → LinearOrder (Option W))}
    {P' : M → LinearOrder (Option W)} (hS : S.Nonempty)
    (hdev : IsCoalitionalDeviationOn D S mkt.prefM P') :
    let reported : MarriageMarket M W := ⟨P', mkt.prefW⟩
    ¬ UnanimousStrictImprovement (S.domRestrict mkt.matchingPreferenceM)
      mkt.galeShapley reported.galeShapley := by
  simpa only [unanimousStrictImprovement_domRestrict_iff, mkt.matchingPreferenceM_lt,
    MarriageMarket.ltM] using mkt.weakGroupStrategyProofOn_galeShapley D mkt.prefM P' S hS hdev
