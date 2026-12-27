/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Classical.Marriage.BlockingLemma
public import MathEconLib.Mechanism.Core.OrdinalGroupStrategyProofness

/-!
# Classical weak group strategy-proofness

Compare the true man-optimal stable matching with a matching stable under the reported rankings.
The women's rankings and the rankings of men outside the coalition are fixed. Gains are evaluated
using the true rankings. An outcome stable under the reports cannot strictly benefit every member
of a nonempty coalition of men.

The argument uses Ayan's blocking lemma and follows Gale and Sotomayor (1985), §6.
[DOI: 10.1016/0166-218X(85)90074-5](https://doi.org/10.1016/0166-218X(85)90074-5).
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket

variable {M W : Type*} {mkt reported : MarriageMarket M W}

/-- With women and noncoalition men reporting truthfully, stability for the reports rules out
strict gains for every member of a nonempty coalition relative to the true man-optimal matching. -/
theorem IsManOptimal.not_forall_ltM_of_reported_stable [Finite M] [Finite W]
    {μ ν : M ≃. W} (hμ : mkt.IsManOptimal μ) (hν : reported.IsStableMatching ν)
    {S : Set M} (hS : S.Nonempty) (hW : reported.prefW = mkt.prefW)
    (hM : ∀ m ∉ S, reported.prefM m = mkt.prefM m) :
    ¬ ∀ m ∈ S, mkt.ltM m (μ m) (ν m) := by
  intro hgain
  obtain ⟨m₀, hm₀⟩ := hS
  have hνW : mkt.IndividuallyRationalW ν := by
    intro w
    unfold IndividuallyRationalForW leW
    rw [← hW]
    exact hν.1.2 w
  obtain ⟨m, w, hm, _, hblock⟩ :=
    IsManOptimal.exists_isBlockingPair_of_ltM mkt hμ hνW (hgain m₀ hm₀)
  have hmS : m ∉ S := fun h ↦ hm (hgain m h)
  refine hν.2.1 m w ⟨?_, ?_⟩
  · change reported.ltM m (ν m) (some w)
    unfold ltM
    rw [hM m hmS]
    exact hblock.1
  · change reported.ltW w (ν.symm w) (some m)
    unfold ltW
    rw [hW]
    exact hblock.2

/-- Man-proposing deferred acceptance is weakly group strategy-proof for the men. -/
theorem not_forall_ltM_galeShapley_report [Fintype M] [Fintype W]
    {S : Set M} (hS : S.Nonempty) (hW : reported.prefW = mkt.prefW)
    (hM : ∀ m ∉ S, reported.prefM m = mkt.prefM m) :
    ¬ ∀ m ∈ S, mkt.ltM m (mkt.galeShapley m) (reported.galeShapley m) :=
  mkt.isManOptimal_galeShapley.not_forall_ltM_of_reported_stable
    reported.isManOptimal_galeShapley.1 hS hW hM

/-- Man-proposing deferred acceptance is weakly group strategy-proof on the men's report domain
`D` when the women's rankings are fixed at `mkt.prefW`. Each man compares assignments using his
ranking at the reference profile. -/
theorem weakGroupStrategyProofOn_galeShapley [Fintype M] [Fintype W]
    (mkt : MarriageMarket M W) (D : Set (M → LinearOrder (Option W))) :
    Mechanism.WeakGroupStrategyProofOn D
      (fun P m ↦ (MarriageMarket.mk P mkt.prefW).galeShapley m)
      (fun P m ↦ (P m).toPreorder) := by
  intro P P' T hT hdev
  exact not_forall_ltM_galeShapley_report
    (mkt := ⟨P, mkt.prefW⟩) (reported := ⟨P', mkt.prefW⟩) hT rfl hdev.2.2

end MathEconLib.Matching.MarriageMarket
