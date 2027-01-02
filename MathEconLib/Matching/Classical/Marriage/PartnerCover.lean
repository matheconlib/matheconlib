/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.CountingBounds
public import MathEconLib.Matching.Classical.Marriage.LoneWolf
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Counting stable matchings from a vertex cover

A registrar observes assignments on just one side of a finite marriage market.
Two men conflict if a woman is mutually acceptable to both. A vertex cover
leaves at most one unobserved candidate per woman. Lone Wolf fixes who is
matched, so the observed assignments determine the whole stable matching.

This refines Georges Khater's partner-assignment bound. The preference graph
replaces the cross-outcome hypothesis of the Lightcone partner-code experiment
(Svyable/lightcone, fcab4d13, experiments/partner-code/PartnerCode.lean).
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket

variable {M W : Type*} (mkt : MarriageMarket M W)

/-- Women who prefer this man to being single and whom he prefers to being single. -/
def mutualPartners (i : M) : Set W :=
  {w | mkt.AcceptableM i w ∧ mkt.AcceptableW w i}

instance decidableMemMutualPartners (i : M) (w : W) :
    Decidable (w ∈ mkt.mutualPartners i) :=
  letI : Decidable (mkt.AcceptableM i w) :=
    (mkt.prefM i).toDecidableLT none (some w)
  letI : Decidable (mkt.AcceptableW w i) :=
    (mkt.prefW w).toDecidableLT none (some i)
  inferInstanceAs (Decidable (mkt.AcceptableM i w ∧ mkt.AcceptableW w i))

/-- Two distinct men compete for at least one mutually acceptable partner.
This graph depends only on preferences. The two candidates need not both
be attainable stable partners. -/
def partnerConflictGraph : SimpleGraph M where
  Adj i j := i ≠ j ∧ ∃ w, w ∈ mkt.mutualPartners i ∧ w ∈ mkt.mutualPartners j
  symm := ⟨fun _ _ ⟨hne, w, hi, hj⟩ => ⟨hne.symm, w, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Check a proposed reporting set using preferences alone. -/
def checksPartnerCover [Fintype M] [Fintype W] [DecidableEq M] (S : Finset M) : Bool :=
  decide (∀ i j : M, i ≠ j → ∀ w : W, w ∈ mkt.mutualPartners i →
    w ∈ mkt.mutualPartners j → i ∈ S ∨ j ∈ S)

/-- A passing check certifies exactly the graph cover condition. -/
theorem checksPartnerCover_iff [Fintype M] [Fintype W] [DecidableEq M] (S : Finset M) :
    mkt.checksPartnerCover S = true ↔ mkt.partnerConflictGraph.IsVertexCover S := by
  rw [checksPartnerCover, decide_eq_true_eq]
  constructor
  · rintro h i j ⟨hne, w, hi, hj⟩
    exact h i j hne w hi hj
  · intro h i j hne w hi hj
    exact h (v := i) (w := j) ⟨hne, w, hi, hj⟩

namespace StableMatching

/-- A matched pair passes both acceptability tests by individual rationality. -/
theorem mem_mutualPartners {mkt : MarriageMarket M W} (μ : mkt.StableMatching)
    {i : M} {w : W} (h : μ.matching i = some w) : w ∈ mkt.mutualPartners i := by
  have hi := μ.isStable.individuallyRationalForM mkt i
  have hw := μ.isStable.individuallyRationalForW mkt w
  unfold IndividuallyRationalForM at hi
  unfold IndividuallyRationalForW at hw
  rw [h] at hi
  rw [μ.matching.eq_some_iff.mpr h] at hw
  constructor
  · let _ := mkt.prefM i
    exact lt_of_le_of_ne hi (by simp)
  · let _ := mkt.prefW w
    exact lt_of_le_of_ne hw (by simp)

variable [Finite M] [Finite W]

/-- The assignments on any vertex cover distinguish all stable outcomes. -/
theorem restrict_injective_of_isVertexCover {S : Set M}
    (hS : mkt.partnerConflictGraph.IsVertexCover S) :
    Function.Injective (fun μ : mkt.StableMatching => fun i : S => μ.matching i.val) := by
  intro μ ν agree
  apply ext mkt
  apply PEquiv.symm_injective
  apply PEquiv.ext
  intro w
  cases hu : μ.matching.symm w with
  | none => exact ((mkt.eq_none_symm_iff_of_stable μ.isStable ν.isStable w).mp hu).symm
  | some i =>
    have hi := μ.matching.eq_some_iff.mp hu
    by_cases h : i ∈ S
    · exact (ν.matching.eq_some_iff.mpr ((congrFun agree ⟨i, h⟩).symm.trans hi)).symm
    cases hv : ν.matching.symm w with
    | none =>
      have hn := (mkt.eq_none_symm_iff_of_stable μ.isStable ν.isStable w).mpr hv
      exact absurd (hu.symm.trans hn) (by simp)
    | some j =>
      have hj := ν.matching.eq_some_iff.mp hv
      by_cases hjS : j ∈ S
      · exact hu.symm.trans (μ.matching.eq_some_iff.mpr ((congrFun agree ⟨j, hjS⟩).trans hj))
      by_contra ne
      have edge : mkt.partnerConflictGraph.Adj i j :=
        ⟨fun e => ne (congrArg some e), w, μ.mem_mutualPartners hi, ν.mem_mutualPartners hj⟩
      exact (hS edge).elim h hjS

/-- One man either always reports the outside option or always reports
a mutually acceptable partner. There is no extra outside-option factor. -/
theorem card_partner_range_le (i : M) :
    Nat.card (Set.range fun μ : mkt.StableMatching => μ.matching i) ≤
      max 1 (Nat.card (mkt.mutualPartners i)) := by
  let R := Set.range fun μ : mkt.StableMatching => μ.matching i
  by_cases h : ∃ μ : mkt.StableMatching, μ.matching i = none
  · obtain ⟨μ, hμ⟩ := h
    have single (x : R) : x.val = none := by
      obtain ⟨ν, he⟩ := x.property
      exact he.symm.trans ((mkt.eq_none_iff_of_stable μ.isStable ν.isStable i).mp hμ)
    have inj : Function.Injective (fun _ : R => ()) :=
      fun x y _ => Subtype.ext ((single x).trans (single y).symm)
    exact (Nat.card_le_card_of_injective _ inj).trans (by simp)
  · have witness (x : R) : ∃ w : mkt.mutualPartners i, some w.val = x.val := by
      obtain ⟨μ, he⟩ := x.property
      cases e : μ.matching i with
      | none => exact (h ⟨μ, e⟩).elim
      | some w => exact ⟨⟨w, μ.mem_mutualPartners e⟩, e.symm.trans he⟩
    choose f hf using witness
    have inj : Function.Injective f := by
      intro x y e
      apply Subtype.ext
      rw [← hf x, ← hf y, e]
    exact (Nat.card_le_card_of_injective f inj).trans (le_max_right _ _)

/-- Count stable matchings by multiplying the sizes of the reporting men's
mutual menus, with a factor of one for an empty menu. The empty product is one. -/
theorem card_le_of_isVertexCover {S : Set M} [Fintype S]
    (hS : mkt.partnerConflictGraph.IsVertexCover S) :
    Nat.card mkt.StableMatching ≤ ∏ i : S, max 1 (Nat.card (mkt.mutualPartners i)) := by
  let R (i : S) := Set.range fun μ : mkt.StableMatching => μ.matching i.val
  let code : mkt.StableMatching → ∀ i : S, R i := fun μ i => ⟨_, μ, rfl⟩
  have inj : Function.Injective code := by
    intro μ ν h
    exact restrict_injective_of_isVertexCover mkt hS
      (funext fun i => congrArg Subtype.val (congrFun h i))
  have bound := Nat.card_le_card_of_injective code inj
  rw [Nat.card_pi] at bound
  exact bound.trans (Finset.prod_le_prod fun i _ => card_partner_range_le mkt i.val)

end StableMatching

/-- Return a certified upper bound when the reporting set covers every conflict.
A failed check gives no conclusion about the number of stable matchings. -/
def partnerCoverBound [Fintype M] [Fintype W] [DecidableEq M] (S : Finset M) : Option ℕ :=
  if mkt.checksPartnerCover S then
    some (∏ i : (S : Set M), max 1 (Fintype.card (mkt.mutualPartners i)))
  else none

/-- The executable certificate uses only the preference profile and proposed reporters. -/
theorem card_le_of_partnerCoverBound [Fintype M] [Fintype W] [DecidableEq M]
    {S : Finset M} {n : ℕ} (h : mkt.partnerCoverBound S = some n) :
    Nat.card mkt.StableMatching ≤ n := by
  unfold partnerCoverBound at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simpa only [Nat.card_eq_fintype_card] using
      StableMatching.card_le_of_isVertexCover mkt ((mkt.checksPartnerCover_iff S).mp hc)
  · contradiction

end MathEconLib.Matching.MarriageMarket
