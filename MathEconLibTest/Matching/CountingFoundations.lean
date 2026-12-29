/-
Copyright (c) 2026 Georges Khater and MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georges Khater, MathEconLib contributors
-/
import MathEconLib.Matching.Classical.Marriage

/-!
# Public counting-foundations interface

These clients import only the marriage umbrella. They pin the threshold generators,
the reservation-cutoff transfer lemmas, the equivalences between numeric ranks
and market preferences, and the counting bounds. Checked applications are in
`MathEconLibTest.Matching.CountingFoundationsApplications`.
-/

namespace MathEconLibTest.Matching.CountingFoundations

open MathEconLib.Matching MarriageMarket

/-! ### Finiteness and counting bounds -/

section Bounds

variable {M W : Type*} (mkt : MarriageMarket M W)

example : Function.Injective (fun μ : mkt.StableMatching => fun m : M => μ.matching m) :=
  StableMatching.matching_apply_injective mkt

-- Finiteness needs only `Finite`, not `Fintype`.
example [Finite M] [Finite W] : Finite mkt.StableMatching := inferInstance

variable [Fintype M] [Fintype W]

example : Nat.card mkt.StableMatching ≤ (Fintype.card W + 1) ^ Fintype.card M :=
  StableMatching.card_le_partner_assignments mkt

example : Nat.card mkt.StableMatching ≤ 2 ^ (Fintype.card M * Fintype.card W) :=
  StableMatching.card_le_two_pow_pairs mkt

example : Nat.card {μ : mkt.StableMatching // SupIrred μ} ≤
    Fintype.card M * (Fintype.card W + 1) :=
  StableMatching.card_supIrred_le mkt

end Bounds

/-! ### Threshold generators -/

section Generators

variable {M W : Type*} (mkt : MarriageMarket M W) [Fintype M] [Fintype W]

example (m : M) (o : Option W) (μ : mkt.StableMatching) :
    StableMatching.MeetsThreshold mkt m o μ ↔ mkt.leM m o (μ.matching m) := Iff.rfl

example (m : M) (o : Option W) :
    StableMatching.thresholdGenerator mkt m o =
      sInf {μ | StableMatching.MeetsThreshold mkt m o μ} := rfl

example {m : M} {o : Option W} {μ : mkt.StableMatching}
    (hμ : StableMatching.MeetsThreshold mkt m o μ) :
    StableMatching.thresholdGenerator mkt m o ≤ μ :=
  StableMatching.thresholdGenerator_le mkt hμ

example (m : M) (o : Option W) :
    InfClosed {μ : mkt.StableMatching | StableMatching.MeetsThreshold mkt m o μ} :=
  StableMatching.infClosed_meetsThreshold mkt m o

example {m : M} {o : Option W}
    (hex : ∃ μ : mkt.StableMatching, StableMatching.MeetsThreshold mkt m o μ) :
    StableMatching.MeetsThreshold mkt m o (StableMatching.thresholdGenerator mkt m o) :=
  StableMatching.thresholdGenerator_meets mkt hex

example {m : M} {o : Option W}
    (hex : ∃ ν : mkt.StableMatching, StableMatching.MeetsThreshold mkt m o ν)
    (μ : mkt.StableMatching) :
    StableMatching.thresholdGenerator mkt m o ≤ μ ↔
      StableMatching.MeetsThreshold mkt m o μ :=
  StableMatching.thresholdGenerator_le_iff mkt hex μ

example (μ : mkt.StableMatching) :
    (Finset.univ : Finset M).sup
      (fun m => StableMatching.thresholdGenerator mkt m (μ.matching m)) = μ :=
  StableMatching.sup_thresholdGenerator_matching mkt μ

example {m : M} {o : Option W} :
    StableMatching.MeetsThreshold mkt m o (StableMatching.thresholdGenerator mkt m o) ↔
      ∃ μ : mkt.StableMatching, StableMatching.MeetsThreshold mkt m o μ :=
  StableMatching.meetsThreshold_thresholdGenerator_iff mkt

example {m : M} {o : Option W}
    (hex : ¬ ∃ μ : mkt.StableMatching, StableMatching.MeetsThreshold mkt m o μ) :
    StableMatching.thresholdGenerator mkt m o = ⊤ :=
  StableMatching.thresholdGenerator_eq_top_of_not_exists mkt hex

example (μ : mkt.StableMatching) (m : M) :
    (StableMatching.thresholdGenerator mkt m (μ.matching m)).matching m = μ.matching m :=
  StableMatching.thresholdGenerator_matching mkt μ m

example (j : {μ : mkt.StableMatching // SupIrred μ}) :
    ∃ m : M, StableMatching.thresholdGenerator mkt m (j.1.matching m) = j.1 :=
  StableMatching.exists_thresholdGenerator_eq mkt j

example : Function.Injective (StableMatching.thresholdIndex mkt) :=
  StableMatching.thresholdIndex_injective mkt

end Generators

/-! ### Two-sided thresholds and observed couples -/

section JointThresholds

open StableMatching

variable {M W : Type*} (mkt : MarriageMarket M W)

example [Finite M] [Finite W]
    (a : M → Option W) (b : W → Option M) :
    (∃ μ : mkt.StableMatching, (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
      ∀ w, mkt.leW w (b w) (μ.matching.symm w)) ↔
    ∀ m w, ∃ μ : mkt.StableMatching,
      mkt.leM m (a m) (μ.matching m) ∧ mkt.leW w (b w) (μ.matching.symm w) :=
  exists_meeting_thresholds_iff_pairwise mkt a b

example [Finite M] [Finite W] {m : M} {w : W}
    (hex : ∃ ν : mkt.StableMatching, ν.matching m = some w) (μ : mkt.StableMatching) :
    μ.matching m = some w ↔
      mkt.leM m (some w) (μ.matching m) ∧ mkt.leW w (some m) (μ.matching.symm w) :=
  matching_eq_some_iff_thresholds mkt hex μ

example [Finite M] [Finite W] (C : Set (M × W)) :
    (∃ μ : mkt.StableMatching, ∀ p ∈ C, μ.matching p.1 = some p.2) ↔
      ∀ p ∈ C, ∀ q ∈ C, ∃ μ : mkt.StableMatching,
        μ.matching p.1 = some p.2 ∧ μ.matching q.1 = some q.2 :=
  exists_matching_couples_iff_pairwise mkt C

variable [Fintype M] [Fintype W]

example {w : W} {o : Option M}
    (hex : ∃ ν : mkt.StableMatching, mkt.leW w o (ν.matching.symm w)) (μ : mkt.StableMatching) :
    μ ≤ womanThresholdGenerator mkt w o ↔ mkt.leW w o (μ.matching.symm w) :=
  le_womanThresholdGenerator_iff mkt hex μ

example (a : M → Option W) (b : W → Option M)
    (ha : ∀ m, ∃ μ : mkt.StableMatching, mkt.leM m (a m) (μ.matching m))
    (hb : ∀ w, ∃ μ : mkt.StableMatching, mkt.leW w (b w) (μ.matching.symm w)) :
    {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
      ∀ w, mkt.leW w (b w) (μ.matching.symm w)} =
      Set.Icc (⨆ m, thresholdGenerator mkt m (a m))
        (⨅ w, womanThresholdGenerator mkt w (b w)) :=
  setOf_meeting_thresholds_eq_Icc mkt a b ha hb

example (a : M → Option W) (b : W → Option M)
    (h : ∀ m w, ∃ μ : mkt.StableMatching,
      mkt.leM m (a m) (μ.matching m) ∧ mkt.leW w (b w) (μ.matching.symm w)) :
    IsLeast {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
        ∀ w, mkt.leW w (b w) (μ.matching.symm w)} (⨆ m, thresholdGenerator mkt m (a m)) ∧
      IsGreatest {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
        ∀ w, mkt.leW w (b w) (μ.matching.symm w)}
        (⨅ w, womanThresholdGenerator mkt w (b w)) :=
  isLeast_isGreatest_meeting_thresholds mkt a b h

example {m : M} {w : W}
    (hex : ∃ ν : mkt.StableMatching, ν.matching m = some w) :
    {μ : mkt.StableMatching | μ.matching m = some w} =
      Set.Icc (thresholdGenerator mkt m (some w)) (womanThresholdGenerator mkt w (some m)) :=
  setOf_matching_eq_some_eq_Icc mkt hex

end JointThresholds

/-! ### Reservation-cutoff transfer -/

section Transfer

variable {M W : Type*} [DecidableEq M] (mkt : MarriageMarket M W)

-- The staged numeric rank proofs unfold the tag and key explicitly.
example (pref : LinearOrder (Option W)) (threshold : W) :
    truncationTag pref threshold none = 1 := by
  simp [truncationTag]

example (pref : LinearOrder (Option W)) (threshold w : W) :
    truncationTag pref threshold (some w) =
      (let := pref; if some threshold ≤ some w then 2 else 0) := by
  simp only [truncationTag]

example (pref : LinearOrder (Option W)) (threshold : W) (a b : Option W) :
    @LE.le (Option W) (truncateOptionOrder pref threshold).toLE a b ↔
      truncationTag pref threshold a < truncationTag pref threshold b ∨
        truncationTag pref threshold a = truncationTag pref threshold b ∧
          @LE.le (Option W) pref.toLE a b := by
  let := pref
  change truncationKey pref threshold a ≤ truncationKey pref threshold b ↔ _
  simp only [truncationKey, Prod.Lex.toLex_le_toLex]

example (pref : LinearOrder (Option W)) (threshold w : W) :
    @LE.le (Option W) (truncateOptionOrder pref threshold).toLE none (some w) ↔
      @LE.le (Option W) pref.toLE (some threshold) (some w) :=
  truncateOptionOrder_none_le_some pref threshold w

example (m m' : M) (threshold x y : W) :
    (mkt.truncateMan m threshold).leM m' (some x) (some y) ↔
      mkt.leM m' (some x) (some y) :=
  truncateMan_leM_some_some mkt m m' threshold x y

example (m m' : M) (threshold : W) (hne : m' ≠ m) (x y : Option W) :
    (mkt.truncateMan m threshold).leM m' x y ↔ mkt.leM m' x y :=
  truncateMan_leM_of_ne mkt m m' threshold hne x y

example (m : M) (threshold w : W) :
    (mkt.truncateMan m threshold).leM m none (some w) ↔
      mkt.leM m (some threshold) (some w) :=
  truncateMan_none_le_some mkt m threshold w

example (m : M) (threshold w : W) :
    (mkt.truncateMan m threshold).ltM m none (some w) ↔
      mkt.leM m (some threshold) (some w) :=
  truncateMan_none_lt_some mkt m threshold w

example {m : M} {threshold w : W} (hacceptable : mkt.leM m none (some threshold))
    (hw : (mkt.truncateMan m threshold).leM m none (some w)) :
    mkt.leM m none (some w) :=
  truncateMan_acceptable_of_acceptable mkt hacceptable hw

example (m : M) (threshold : W) :
    (∀ w, (mkt.truncateMan m threshold).leM m none (some w) →
      mkt.leM m none (some w)) ↔ mkt.leM m none (some threshold) :=
  truncateMan_acceptable_subset_iff mkt m threshold

example {m : M} {threshold w : W} (hunacceptable : mkt.leM m (some threshold) none)
    (hw : mkt.leM m none (some w)) :
    (mkt.truncateMan m threshold).leM m none (some w) :=
  truncateMan_acceptable_of_unacceptable mkt hunacceptable hw

example {μ : M ≃. W} {m : M} {threshold current : W}
    (hμ : mkt.IsStableMatching μ) (hcurrent : μ m = some current)
    (hthreshold : mkt.leM m (some threshold) (some current)) :
    (mkt.truncateMan m threshold).IsStableMatching μ :=
  stable_truncateMan_of_stable mkt hμ hcurrent hthreshold

example {μ : M ≃. W} {m : M} {threshold current : W}
    (hacceptable : mkt.leM m none (some threshold))
    (hμ : (mkt.truncateMan m threshold).IsStableMatching μ)
    (hcurrent : μ m = some current) : mkt.IsStableMatching μ :=
  stable_of_stable_truncateMan mkt hacceptable hμ hcurrent

end Transfer

/-! ### Numeric ranks and market preferences for equal population sizes -/

section Ranks

example {n : Nat} : Function.Injective (@optionIndex n) := optionIndex_injective

example {n : Nat} (o : Option (Fin n)) : optionIndex o = finSuccEquivLast.symm o :=
  optionIndex_eq_finSuccEquivLast_symm o

variable (p : BalancedRankInput)

example (m : Fin p.men.length) (a b : Option (Fin p.men.length)) :
    p.market.leM m a b ↔
      rankAt p.men m.val (optionIndex a).val ≤ rankAt p.men m.val (optionIndex b).val :=
  p.leM_iff m a b

example (m : Fin p.men.length) (a b : Option (Fin p.men.length)) :
    p.market.ltM m a b ↔
      rankAt p.men m.val (optionIndex a).val < rankAt p.men m.val (optionIndex b).val :=
  p.ltM_iff m a b

example (w : Fin p.men.length) (a b : Option (Fin p.men.length)) :
    p.market.leW w a b ↔
      rankAt p.women w.val (optionIndex a).val ≤ rankAt p.women w.val (optionIndex b).val :=
  p.leW_iff w a b

example (w : Fin p.men.length) (a b : Option (Fin p.men.length)) :
    p.market.ltW w a b ↔
      rankAt p.women w.val (optionIndex a).val < rankAt p.women w.val (optionIndex b).val :=
  p.ltW_iff w a b

end Ranks

end MathEconLibTest.Matching.CountingFoundations
