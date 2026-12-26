/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Classical.Marriage.Basic
public import MathEconLib.Matching.Continuum.Stability

/-!
# Agreement with classical marriage stability

A measured matching map is a complete classical matching after forgetting its measure structure.
When classical preferences and utilities give the same comparisons, including the outside option,
their pointwise stability predicates agree. The representation hypothesis is explicit: utility
profiles with ties need not represent a classical market's linear preferences. No finiteness or
existence theorem is used. Pointwise stability implies distributional stability under the
measurability hypotheses of `PointwiseStable.toMatchingMeasure`.
-/

@[expose] public section

namespace MathEconLib.Matching.Continuum.MatchingMap

open MeasureTheory Preferences

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B}

/-- Forgetting measure structure preserves blocking under the same partner comparisons. -/
theorem isBlockingPair_iff_classical (f : MatchingMap μ ν) (u : PartnerUtilities A B)
    (mkt : MarriageMarket A B) (hpref : mkt.toPartnerComparisons = u.toPartnerComparisons)
    (a : A) (b : B) :
    f.IsBlockingPair u a b ↔
      mkt.IsBlockingPair f.toMeasurableEquiv.toEquiv.toPEquiv a b := by
  simp only [MarriageMarket.IsBlockingPair, hpref, ← Equiv.toPEquiv_symm]
  rfl

/-- Classical stability and pointwise stability agree for a utility representation of the market. -/
theorem pointwiseStable_iff_classical (f : MatchingMap μ ν) (u : PartnerUtilities A B)
    (mkt : MarriageMarket A B) (hpref : mkt.toPartnerComparisons = u.toPartnerComparisons) :
    f.PointwiseStable u ↔ mkt.IsStableMatching f.toMeasurableEquiv.toEquiv.toPEquiv := by
  have hComparisons := mkt.toPartnerComparisons_eq_ofPreferences.symm.trans hpref
  have hIL (a : A) (b : B) : mkt.leM a none (some b) ↔ u.outsideLeft a ≤ u.left a b := by
    have h := not_congr (Iff.of_eq (congrArg (fun p ↦ p.left a (some b) none) hComparisons))
    simpa only [mkt.leM_iff_preferenceM_le, PartnerComparisons.ofPreferences_left,
      PartnerUtilities.toPartnerComparisons_left, Option.elim_some, Option.elim_none,
      CompletePreference.not_lt, not_lt] using h
  have hIR (b : B) (a : A) : mkt.leW b none (some a) ↔ u.outsideRight b ≤ u.right b a := by
    have h := not_congr (Iff.of_eq (congrArg (fun p ↦ p.right b (some a) none) hComparisons))
    simpa only [mkt.leW_iff_preferenceW_le, PartnerComparisons.ofPreferences_right,
      PartnerUtilities.toPartnerComparisons_right, Option.elim_some, Option.elim_none,
      CompletePreference.not_lt, not_lt] using h
  have hi : mkt.IndividuallyRational f.toMeasurableEquiv.toEquiv.toPEquiv ↔
      f.IndividuallyRational u := by
    constructor
    · intro h a
      constructor
      · exact (hIL a (f a)).mp (by simpa [MarriageMarket.IndividuallyRationalForM] using h.1 a)
      · exact (hIR (f a) a).mp (by
          simpa [MarriageMarket.IndividuallyRationalForW, ← Equiv.toPEquiv_symm] using h.2 (f a))
    · intro h
      constructor
      · intro a
        simpa [MarriageMarket.IndividuallyRationalForM] using (hIL a (f a)).mpr (h a).1
      · intro b
        simpa [MarriageMarket.IndividuallyRationalForW, ← Equiv.toPEquiv_symm, symm] using
          (hIR b (f.symm b)).mpr (by simpa [graphMap] using (h (f.symm b)).2)
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hi, mkt.unblocked_iff_no_blockingPair]
  simp only [← f.isBlockingPair_iff_classical u mkt hpref, Unblocked]

end MathEconLib.Matching.Continuum.MatchingMap
