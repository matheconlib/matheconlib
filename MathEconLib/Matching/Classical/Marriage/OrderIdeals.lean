/-
Copyright (c) 2026 Georges Khater, Yuanhongde Wang, Tetsuya Kaji and MathEconLib contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georges Khater, MathEconLib contributors, Yuanhongde Wang, Tetsuya Kaji
-/
module

public import MathEconLib.Matching.Classical.Marriage.Distributive
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.SupClosed

/-!
# Threshold generators for the stable marriage lattice

An intrinsic ideal representation is supplied by `StableMatching.lowerSetSupIrred`.
Here a man and a partner threshold define the least stable matching meeting that
threshold, when one exists. Every join-irreducible stable matching is one of
these generators. `thresholdGenerator_le_iff` exposes the least-realization
property for feasible thresholds, and `sup_thresholdGenerator_matching`
decomposes any stable matching into its attained-threshold generators.

For two-sided floors, `exists_meeting_thresholds_iff_pairwise` checks feasibility one
cross-side pair at a time. For individually feasible floors, `setOf_meeting_thresholds_eq_Icc`
describes all solutions; `isLeast_isGreatest_meeting_thresholds` gives both optimal endpoints
when the pairwise test passes. For partial observations, `exists_matching_couples_iff_pairwise`
tests joint consistency of observed couples, including each couple with itself.

The interval and observed-couple results were contributed by
[Tetsuya Kaji](https://github.com/matheconlib/matheconlib/pull/1963#pullrequestreview-6542598970).
-/

@[expose] public section

namespace MathEconLib.Matching

universe u v

namespace MarriageMarket

variable {M : Type u} {W : Type v} (mkt : MarriageMarket M W)
variable [Fintype M] [Fintype W]

namespace StableMatching

/-- Stable matchings in which man `m` gets an assignment at least `o`. -/
def MeetsThreshold (m : M) (o : Option W) (μ : mkt.StableMatching) : Prop :=
  mkt.leM m o (μ.matching m)

/-- Greatest lower bound of stable matchings meeting a coordinate threshold.
When the threshold is feasible, this is its least stable realization. -/
noncomputable def thresholdGenerator (m : M) (o : Option W) :
    mkt.StableMatching :=
  sInf {μ | MeetsThreshold mkt m o μ}

theorem thresholdGenerator_le {m : M} {o : Option W} {μ : mkt.StableMatching}
    (hμ : MeetsThreshold mkt m o μ) :
    thresholdGenerator mkt m o ≤ μ :=
  sInf_le hμ

theorem meetsThreshold_inf {m : M} {o : Option W}
    {μ ν : mkt.StableMatching}
    (hμ : MeetsThreshold mkt m o μ) (hν : MeetsThreshold mkt m o ν) :
    MeetsThreshold mkt m o (μ ⊓ ν) := by
  let := mkt.prefM m
  change o ≤ (μ ⊓ ν).matching m
  rw [matching_inf_apply]
  exact le_min hμ hν

/-- Stable matchings meeting a threshold are closed under meets. -/
theorem infClosed_meetsThreshold (m : M) (o : Option W) :
    InfClosed {μ : mkt.StableMatching | MeetsThreshold mkt m o μ} :=
  fun _ hμ _ hν => meetsThreshold_inf mkt hμ hν

/-- A feasible threshold is met by its least stable realization. -/
theorem thresholdGenerator_meets {m : M} {o : Option W}
    (hex : ∃ μ : mkt.StableMatching, MeetsThreshold mkt m o μ) :
    MeetsThreshold mkt m o (thresholdGenerator mkt m o) :=
  (infClosed_meetsThreshold mkt m o).sInf_mem_of_nonempty (Set.toFinite _) hex
    subset_rfl

/-- For a feasible threshold, its generator lies below exactly the stable
matchings that meet it. Feasibility is necessary: an infeasible threshold has
generator `⊤`, which lies below itself without meeting the threshold. -/
theorem thresholdGenerator_le_iff {m : M} {o : Option W}
    (hex : ∃ ν : mkt.StableMatching, MeetsThreshold mkt m o ν)
    (μ : mkt.StableMatching) :
    thresholdGenerator mkt m o ≤ μ ↔ MeetsThreshold mkt m o μ := by
  constructor
  · intro h
    let := mkt.prefM m
    exact (thresholdGenerator_meets mkt hex).trans
      ((le_iff_menWeaklyPrefer mkt).mp h m)
  · exact thresholdGenerator_le mkt

/-- An infeasible threshold has the empty meet, so its generator is the top
(man-optimal) stable matching, which does not meet the threshold. -/
theorem thresholdGenerator_eq_top_of_not_exists {m : M} {o : Option W}
    (hex : ¬ ∃ μ : mkt.StableMatching, MeetsThreshold mkt m o μ) :
    thresholdGenerator mkt m o = ⊤ := by
  have hempty : {μ : mkt.StableMatching | MeetsThreshold mkt m o μ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun μ hμ => hex ⟨μ, hμ⟩
  rw [thresholdGenerator, hempty, sInf_empty]

/-- The generator meets its threshold exactly when the threshold is feasible. -/
theorem meetsThreshold_thresholdGenerator_iff {m : M} {o : Option W} :
    MeetsThreshold mkt m o (thresholdGenerator mkt m o) ↔
      ∃ μ : mkt.StableMatching, MeetsThreshold mkt m o μ :=
  ⟨fun h => ⟨_, h⟩, thresholdGenerator_meets mkt⟩

/-- The generator at an attained threshold keeps that man's assignment fixed. -/
theorem thresholdGenerator_matching (μ : mkt.StableMatching) (m : M) :
    (thresholdGenerator mkt m (μ.matching m)).matching m = μ.matching m := by
  let := mkt.prefM m
  have hmem : MeetsThreshold mkt m (μ.matching m) μ := le_rfl
  have hle := thresholdGenerator_le mkt hmem
  have hleft : mkt.leM m
      ((thresholdGenerator mkt m (μ.matching m)).matching m) (μ.matching m) :=
    (le_iff_menWeaklyPrefer mkt).mp hle m
  have hright : mkt.leM m (μ.matching m)
      ((thresholdGenerator mkt m (μ.matching m)).matching m) :=
    thresholdGenerator_meets mkt ⟨μ, hmem⟩
  exact le_antisymm hleft hright

/-- Every stable matching is the finite join of its attained-threshold
generators, one for each man. This also covers an empty population. -/
theorem sup_thresholdGenerator_matching (μ : mkt.StableMatching) :
    (Finset.univ : Finset M).sup
      (fun m => thresholdGenerator mkt m (μ.matching m)) = μ := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro m _
    apply thresholdGenerator_le mkt
    let := mkt.prefM m
    exact le_rfl
  · apply (le_iff_menWeaklyPrefer mkt).mpr
    intro m
    have hmember : thresholdGenerator mkt m (μ.matching m) ≤
        (Finset.univ : Finset M).sup
          (fun m => thresholdGenerator mkt m (μ.matching m)) :=
      Finset.le_sup (f := fun m => thresholdGenerator mkt m (μ.matching m))
        (Finset.mem_univ m)
    have hcoord := (le_iff_menWeaklyPrefer mkt).mp hmember m
    rw [thresholdGenerator_matching mkt μ m] at hcoord
    exact hcoord

/-- Greatest stable matching, in the men's order, in which woman `w` gets an assignment at
least `o`, when one exists. If the threshold is infeasible, this is `⊥`. -/
noncomputable def womanThresholdGenerator (w : W) (o : Option M) : mkt.StableMatching :=
  (symmEquiv mkt).symm (thresholdGenerator mkt.symm w o)

/-- A feasible threshold for a woman is met exactly by the stable matchings below its
generator. -/
theorem le_womanThresholdGenerator_iff {w : W} {o : Option M}
    (hex : ∃ ν : mkt.StableMatching, mkt.leW w o (ν.matching.symm w)) (μ : mkt.StableMatching) :
    μ ≤ womanThresholdGenerator mkt w o ↔ mkt.leW w o (μ.matching.symm w) := by
  obtain ⟨ν, hν⟩ := hex
  rw [← (symmOrderIso mkt).le_iff_le]
  change symmEquiv mkt ((symmEquiv mkt).symm _) ≤ symmEquiv mkt μ ↔ _
  rw [Equiv.apply_symm_apply]
  exact thresholdGenerator_le_iff mkt.symm ⟨symmEquiv mkt ν, hν⟩ (symmEquiv mkt μ)

/-- When each threshold is feasible on its own, the stable matchings meeting all of them form
an order interval. It is empty when the lower endpoint is not below the upper one. -/
theorem setOf_meeting_thresholds_eq_Icc (a : M → Option W) (b : W → Option M)
    (ha : ∀ m, ∃ μ : mkt.StableMatching, mkt.leM m (a m) (μ.matching m))
    (hb : ∀ w, ∃ μ : mkt.StableMatching, mkt.leW w (b w) (μ.matching.symm w)) :
    {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
      ∀ w, mkt.leW w (b w) (μ.matching.symm w)} =
      Set.Icc (⨆ m, thresholdGenerator mkt m (a m))
        (⨅ w, womanThresholdGenerator mkt w (b w)) := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, iSup_le_iff, le_iInf_iff]
  exact and_congr (forall_congr' fun m => (thresholdGenerator_le_iff mkt (ha m) μ).symm)
    (forall_congr' fun w => (le_womanThresholdGenerator_iff mkt (hb w) μ).symm)

/-- If every cross-side pair of thresholds is feasible, the endpoints of the interval are the
least and greatest stable matchings meeting all thresholds, in the men's order. The first is
the feasible outcome every woman weakly prefers, and the second the one every man does. The
pairwise witnesses need not match the two agents to each other. -/
theorem isLeast_isGreatest_meeting_thresholds (a : M → Option W) (b : W → Option M)
    (h : ∀ m w, ∃ μ : mkt.StableMatching,
      mkt.leM m (a m) (μ.matching m) ∧ mkt.leW w (b w) (μ.matching.symm w)) :
    IsLeast {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
        ∀ w, mkt.leW w (b w) (μ.matching.symm w)} (⨆ m, thresholdGenerator mkt m (a m)) ∧
      IsGreatest {μ : mkt.StableMatching | (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
        ∀ w, mkt.leW w (b w) (μ.matching.symm w)}
        (⨅ w, womanThresholdGenerator mkt w (b w)) := by
  have ha (m) : ∃ μ : mkt.StableMatching, mkt.leM m (a m) (μ.matching m) := by
    cases hm : a m with
    | none => exact ⟨⊤, (⊤ : mkt.StableMatching).isStable.1.1 m⟩
    | some w => exact (h m w).imp fun _ hμ => hm ▸ hμ.1
  have hb (w) : ∃ μ : mkt.StableMatching, mkt.leW w (b w) (μ.matching.symm w) := by
    cases hw : b w with
    | none => exact ⟨⊤, (⊤ : mkt.StableMatching).isStable.1.2 w⟩
    | some m => exact (h m w).imp fun _ hμ => hw ▸ hμ.2
  have hle : (⨆ m, thresholdGenerator mkt m (a m)) ≤
      ⨅ w, womanThresholdGenerator mkt w (b w) := iSup_le fun m => le_iInf fun w => by
    obtain ⟨μ, hm, hw⟩ := h m w
    exact (thresholdGenerator_le mkt hm).trans
      ((le_womanThresholdGenerator_iff mkt ⟨μ, hw⟩ μ).2 hw)
  rw [setOf_meeting_thresholds_eq_Icc mkt a b ha hb]
  exact ⟨isLeast_Icc hle, isGreatest_Icc hle⟩

omit [Fintype M] [Fintype W] in
/-- Two-sided partner thresholds are jointly feasible exactly when every cross-side
pair of thresholds is feasible. No separate individual feasibility or nonemptiness
assumptions are needed: if one side is empty, the other can only ask for `none`. -/
theorem exists_meeting_thresholds_iff_pairwise [Finite M] [Finite W]
    (a : M → Option W) (b : W → Option M) :
    (∃ μ : mkt.StableMatching, (∀ m, mkt.leM m (a m) (μ.matching m)) ∧
      ∀ w, mkt.leW w (b w) (μ.matching.symm w)) ↔
    ∀ m w, ∃ μ : mkt.StableMatching,
      mkt.leM m (a m) (μ.matching m) ∧ mkt.leW w (b w) (μ.matching.symm w) := by
  constructor
  · rintro ⟨μ, ha, hb⟩ m w
    exact ⟨μ, ha m, hb w⟩
  · intro h
    let := Fintype.ofFinite M
    let := Fintype.ofFinite W
    exact ⟨_, (isLeast_isGreatest_meeting_thresholds mkt a b h).1.1⟩

omit [Fintype M] [Fintype W] in
/-- If `m` and `w` are matched in some stable matching, the stable matchings that match them
are exactly those meeting both of their thresholds. -/
theorem matching_eq_some_iff_thresholds [Finite M] [Finite W] {m : M} {w : W}
    (hex : ∃ ν : mkt.StableMatching, ν.matching m = some w) (μ : mkt.StableMatching) :
    μ.matching m = some w ↔
      mkt.leM m (some w) (μ.matching m) ∧ mkt.leW w (some m) (μ.matching.symm w) := by
  let := mkt.prefM m
  let := mkt.prefW w
  constructor
  · intro h
    rw [h, (PEquiv.eq_some_iff _).2 h]
    exact ⟨le_refl (some w), le_refl (some m)⟩
  · rintro ⟨hm, hw⟩
    let := Fintype.ofFinite M
    let := Fintype.ofFinite W
    obtain ⟨ν, hν⟩ := hex
    have hinf : (μ ⊓ ν).matching m = some w := by
      rw [matching_inf_apply, hν]
      exact min_eq_right hm
    have hw' := (le_iff_womenWeaklyPrefer mkt).1 (inf_le_left : μ ⊓ ν ≤ μ) w
    rw [(PEquiv.eq_some_iff _).2 hinf] at hw'
    exact (PEquiv.eq_some_iff _).1 (le_antisymm hw' hw)

/-- The stable matchings containing a given stable pair form an order interval. -/
theorem setOf_matching_eq_some_eq_Icc {m : M} {w : W}
    (hex : ∃ ν : mkt.StableMatching, ν.matching m = some w) :
    {μ : mkt.StableMatching | μ.matching m = some w} =
      Set.Icc (thresholdGenerator mkt m (some w)) (womanThresholdGenerator mkt w (some m)) := by
  ext μ
  obtain ⟨ν, hν⟩ := id hex
  have h := (matching_eq_some_iff_thresholds mkt hex ν).1 hν
  rw [Set.mem_ofPred_eq, matching_eq_some_iff_thresholds mkt hex, Set.mem_Icc,
    thresholdGenerator_le_iff mkt ⟨ν, h.1⟩, le_womanThresholdGenerator_iff mkt ⟨ν, h.2⟩]
  rfl

omit [Fintype M] [Fintype W] in
/-- A set of observed couples is consistent with one stable matching exactly when every pair of
them, including a couple paired with itself, is jointly consistent with stability. The diagonal
case checks that each couple is matched in some stable matching. -/
theorem exists_matching_couples_iff_pairwise [Finite M] [Finite W] (C : Set (M × W)) :
    (∃ μ : mkt.StableMatching, ∀ p ∈ C, μ.matching p.1 = some p.2) ↔
      ∀ p ∈ C, ∀ q ∈ C, ∃ μ : mkt.StableMatching,
        μ.matching p.1 = some p.2 ∧ μ.matching q.1 = some q.2 := by
  constructor
  · rintro ⟨μ, h⟩ p hp q hq
    exact ⟨μ, h p hp, h q hq⟩
  · intro h
    let := Fintype.ofFinite M
    let := Fintype.ofFinite W
    have hs (p) (hp : p ∈ C) : ∃ ν : mkt.StableMatching, ν.matching p.1 = some p.2 :=
      (h p hp p hp).imp fun _ => And.left
    have key (p) (hp : p ∈ C) (μ : mkt.StableMatching) : μ.matching p.1 = some p.2 ↔ _ :=
      Set.ext_iff.1 (setOf_matching_eq_some_eq_Icc mkt (hs p hp)) μ
    refine ⟨⨆ p ∈ C, thresholdGenerator mkt p.1 (some p.2), fun p hp => (key p hp _).2
      ⟨le_iSup₂ (f := fun (p : M × W) (_ : p ∈ C) => thresholdGenerator mkt p.1 (some p.2)) p hp,
        iSup₂_le fun q hq => ?_⟩⟩
    obtain ⟨μ, hp', hq'⟩ := h p hp q hq
    exact ((key q hq μ).1 hq').1.trans ((key p hp μ).1 hp').2

/-- Every intrinsic join-irreducible has a coordinate threshold that generates it. -/
theorem exists_thresholdGenerator_eq (j : {μ : mkt.StableMatching // SupIrred μ}) :
    ∃ m : M, thresholdGenerator mkt m (j.1.matching m) = j.1 := by
  classical
  have hle : j.1 ≤
      (Finset.univ : Finset M).sup
        (fun m => thresholdGenerator mkt m (j.1.matching m)) :=
    (sup_thresholdGenerator_matching mkt j.1).ge
  obtain ⟨m, _, hj⟩ := j.2.supPrime.le_finset_sup.mp hle
  refine ⟨m, le_antisymm ?_ hj⟩
  have hmem : MeetsThreshold mkt m (j.1.matching m) j.1 := by
    let := mkt.prefM m
    exact le_rfl
  exact thresholdGenerator_le mkt hmem

/-- A canonical coordinate witness selected for a join-irreducible matching. -/
noncomputable def thresholdIndex
    (j : {μ : mkt.StableMatching // SupIrred μ}) : M × Option W :=
  let m := Classical.choose (exists_thresholdGenerator_eq mkt j)
  (m, j.1.matching m)

theorem thresholdIndex_generator
    (j : {μ : mkt.StableMatching // SupIrred μ}) :
    thresholdGenerator mkt (thresholdIndex mkt j).1 (thresholdIndex mkt j).2 = j.1 :=
  Classical.choose_spec (exists_thresholdGenerator_eq mkt j)

theorem thresholdIndex_injective :
    Function.Injective (thresholdIndex mkt) := by
  intro j k h
  apply Subtype.ext
  calc
    j.1 = thresholdGenerator mkt (thresholdIndex mkt j).1
        (thresholdIndex mkt j).2 := (thresholdIndex_generator mkt j).symm
    _ = thresholdGenerator mkt (thresholdIndex mkt k).1
        (thresholdIndex mkt k).2 := by rw [h]
    _ = k.1 := thresholdIndex_generator mkt k

/-- The intrinsic join-irreducible poset has at most one generator per
man and possible assignment. -/
theorem card_supIrred_le :
    Nat.card {μ : mkt.StableMatching // SupIrred μ} ≤
      Fintype.card M * (Fintype.card W + 1) := by
  classical
  have h := Nat.card_le_card_of_injective _ (thresholdIndex_injective mkt)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option] using h

end StableMatching
end MarriageMarket
end MathEconLib.Matching
