/-
Copyright (c) 2026 Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Matching.Classical.Marriage.FixedPointConvergence
public import MathEconLib.ForMathlib.Order.IterateFiniteSet

/-!
# Classical deferred acceptance with simultaneous proposal rounds

This is the usual (man-proposing) Gale–Shapley algorithm, expressed via its set
of rejected pairs. In each round every man proposes to his most-preferred
acceptable woman who has not rejected him yet (if any); each woman retains her
best acceptable proposal (if any) and rejects all others. A held man repeats his
proposal, so only rejected men advance down their preference lists.

The proof follows the classical argument: held proposals survive to the next
round, women's holdings improve, and a pair in any stable matching is never
rejected. These invariants give stability and man-optimality independently of
the contracts fixed-point proof. Exchanging the two sides gives the same direct
correctness proof for the woman-proposing algorithm. Uniqueness of each
side-optimal stable matching then identifies the classical output with the
corresponding generalized deferred-acceptance endpoint. The two algorithms need
not have the same intermediate states or number of rounds.

`Marriage.DeferredAcceptanceFixedPoints` supplies a second correctness proof
through a canonical fixed-point certificate and inherits correctness from the
contracts theory without using the direct endpoint correctness theorems here.

The definitions here use the existing set-valued preference-choice interface
and are noncomputable. They specify actual successive proposal rounds; they
do not define an algorithm to be its already-known optimal endpoint.
-/

@[expose] public section

namespace MathEconLib.Matching

open Function OrderDual

universe u v

namespace MarriageMarket

variable {M : Type u} {W : Type v}
variable (mkt : MarriageMarket M W) [Fintype M] [Fintype W]

/-- Current proposals: each man selects his best unrejected acceptable woman. -/
noncomputable def gsProposals (R : Set (M × W)) : Set (M × W) :=
  {p | some p.2 = mkt.bestM p.1 Rᶜ}

/-- Proposals retained by their recipients in the current round. -/
noncomputable def gsHeld (R : Set (M × W)) : Set (M × W) :=
  {p | p ∈ mkt.gsProposals R ∧
    some p.1 = mkt.bestW p.2 (mkt.gsProposals R)}

/-- Add every current rejection to the rejection history. -/
noncomputable def gsStep (R : Set (M × W)) : Set (M × W) :=
  R ∪ (mkt.gsProposals R \ mkt.gsHeld R)

/-- Rejection history after `n` simultaneous proposal rounds. -/
noncomputable def gsRejected (n : ℕ) : Set (M × W) :=
  mkt.gsStep^[n] ∅

@[simp] theorem gsRejected_zero : mkt.gsRejected 0 = ∅ := rfl

theorem gsRejected_succ (n : ℕ) :
    mkt.gsRejected (n + 1) = mkt.gsStep (mkt.gsRejected n) :=
  Function.iterate_succ_apply' _ _ _

theorem gs_subset_step (R : Set (M × W)) : R ⊆ mkt.gsStep R :=
  Set.subset_union_left

omit [Fintype M] in
theorem gs_proposal_not_rejected {R : Set (M × W)} {m : M} {w : W}
    (hp : (m, w) ∈ mkt.gsProposals R) : (m, w) ∉ R := by
  change some w = mkt.bestM m Rᶜ at hp
  have hmem := mkt.bestM_mem_menuM m Rᶜ
  rw [← hp] at hmem
  exact mkt.some_mem_menuM.mp hmem

/-- If the best proposal to a woman is a man, it is indeed a proposal. -/
theorem gs_bestW_mem {R : Set (M × W)} {m : M} {w : W}
    (h : mkt.bestW w (mkt.gsProposals R) = some m) :
    (m, w) ∈ mkt.gsProposals R := by
  have hmem := mkt.bestW_mem_menuW w (mkt.gsProposals R)
  rw [h] at hmem
  exact mkt.some_mem_menuW.mp hmem

/-- A man whose proposal is retained makes the same proposal next round. -/
theorem gs_held_proposes_next {R : Set (M × W)} {m : M} {w : W}
    (hh : (m, w) ∈ mkt.gsHeld R) :
    (m, w) ∈ mkt.gsProposals (mkt.gsStep R) := by
  let := mkt.prefM m
  have hbest : some w = mkt.bestM m Rᶜ := hh.1
  have hnew : (m, w) ∉ mkt.gsStep R := by
    rintro (hR | ⟨_, hn⟩)
    · exact mkt.gs_proposal_not_rejected hh.1 hR
    · exact hn hh
  have hle : mkt.bestM m (mkt.gsStep R)ᶜ ≤ mkt.bestM m Rᶜ :=
    mkt.bestM_mono (fun _ hx hR => hx (Or.inl hR))
  have hge : some w ≤ mkt.bestM m (mkt.gsStep R)ᶜ :=
    mkt.le_bestM_of_mem (mkt.some_mem_menuM.mpr hnew)
  change some w = mkt.bestM m (mkt.gsStep R)ᶜ
  exact le_antisymm hge (by simpa only [← hbest] using hle)

/-- Women's best proposals weakly improve from one round to the next. -/
theorem gs_women_improve (R : Set (M × W)) (w : W) :
    mkt.leW w (mkt.bestW w (mkt.gsProposals R))
      (mkt.bestW w (mkt.gsProposals (mkt.gsStep R))) := by
  cases hbest : mkt.bestW w (mkt.gsProposals R) with
  | none => exact mkt.none_le_bestW w _
  | some m =>
      have hh : (m, w) ∈ mkt.gsHeld R :=
        ⟨mkt.gs_bestW_mem hbest, hbest.symm⟩
      exact mkt.le_bestW_of_mem
        (mkt.some_mem_menuW.mpr (mkt.gs_held_proposes_next hh))

/-- When a run rejects a pair outside the seed, the woman strictly prefers her
current best option to that man. The best option may be to remain unmatched. -/
theorem gs_iterate_rejected_below_holding (n : ℕ) {R₀ : Set (M × W)} {m : M} {w : W}
    (hR : (m, w) ∈ mkt.gsStep^[n] R₀) (hseed : (m, w) ∉ R₀) :
    mkt.ltW w (some m) (mkt.bestW w (mkt.gsProposals (mkt.gsStep^[n] R₀))) := by
  let := mkt.prefW w
  induction n with
  | zero => exact (hseed hR).elim
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at hR ⊢
      apply lt_of_lt_of_le _ (mkt.gs_women_improve (mkt.gsStep^[n] R₀) w)
      rcases hR with hR | ⟨hp, hnh⟩
      · exact ih hR
      · have hle : some m ≤ mkt.bestW w (mkt.gsProposals (mkt.gsStep^[n] R₀)) :=
          mkt.le_bestW_of_mem (mkt.some_mem_menuW.mpr hp)
        exact lt_of_le_of_ne hle (fun heq => hnh ⟨hp, heq⟩)

/-- Every rejected man lies strictly below the woman's current best proposal.
This is the classical invariant that prevents a rejected pair from blocking
the terminal matching. -/
theorem gs_rejected_below_holding (n : ℕ) {m : M} {w : W}
    (hR : (m, w) ∈ mkt.gsRejected n) :
    mkt.ltW w (some m)
      (mkt.bestW w (mkt.gsProposals (mkt.gsRejected n))) :=
  mkt.gs_iterate_rejected_below_holding n hR (by simp)

/-! ## The classical first-rejection argument -/

omit [Fintype M] in
/-- If a rejection history avoids a matching, each man's next proposal is at
least as good as his assignment in that matching. -/
theorem gs_assignment_le_proposal {R : Set (M × W)} {ν : M ≃. W}
    (hR : ∀ p ∈ R, p ∉ mkt.graphOf ν) (m : M) :
    mkt.leM m (ν m) (mkt.bestM m Rᶜ) := by
  cases hνm : ν m with
  | none => exact mkt.none_le_bestM m _
  | some w =>
      have hn : (m, w) ∉ R :=
        fun hr => hR (m, w) hr (mkt.mem_graphOf.mpr hνm)
      exact mkt.le_bestM_of_mem (mkt.some_mem_menuM.mpr hn)

/-- A single proposal round preserves the absence of stable pairs from the
rejection history. If a woman rejected her stable partner for another man,
that man and woman would block the alleged stable matching. -/
theorem gs_step_avoids_stable {R : Set (M × W)} {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν)
    (hR : ∀ p ∈ R, p ∉ mkt.graphOf ν) :
    ∀ p ∈ mkt.gsStep R, p ∉ mkt.graphOf ν := by
  rintro ⟨m, w⟩ (hr | ⟨hp, hnh⟩) hpair
  · exact hR (m, w) hr hpair
  · have hνw : ν.symm w = some m := mkt.mem_graphOf_symm.mp hpair
    have hstrict : mkt.ltW w (some m) (mkt.bestW w (mkt.gsProposals R)) := by
      let := mkt.prefW w
      have hle : some m ≤ mkt.bestW w (mkt.gsProposals R) :=
        mkt.le_bestW_of_mem (mkt.some_mem_menuW.mpr hp)
      exact lt_of_le_of_ne hle (fun heq => hnh ⟨hp, heq⟩)
    cases hbest : mkt.bestW w (mkt.gsProposals R) with
    | none =>
        let := mkt.prefW w
        have hir : (none : Option M) ≤ some m := by
          have := hν.1.2 w
          simpa only [IndividuallyRationalForW, hνw, leW] using this
        have hlt : some m < (none : Option M) := by
          simpa only [hbest, ltW] using hstrict
        exact (not_lt_of_ge hir) hlt
    | some m' =>
        have hp' : (m', w) ∈ mkt.gsProposals R := mkt.gs_bestW_mem hbest
        have hbestM : some w = mkt.bestM m' Rᶜ := hp'
        have hw : mkt.ltW w (ν.symm w) (some m') := by
          simpa only [hνw, hbest] using hstrict
        have hm : mkt.ltM m' (ν m') (some w) := by
          let := mkt.prefM m'
          have hle : ν m' ≤ some w := by
            have := mkt.gs_assignment_le_proposal hR m'
            simpa only [← hbestM, leM] using this
          apply lt_of_le_of_ne hle
          intro heq
          have he : m = m' :=
            mkt.graphOf_leftUnique ν hpair (mkt.mem_graphOf.mpr heq)
          subst m'
          let := mkt.prefW w
          have hbad : some m < some m := by simpa only [hνw, ltW] using hw
          exact (lt_irrefl _) hbad
        exact hν.2.1 m' w ⟨hm, hw⟩

/-- A stable matching disjoint from an initial rejection history remains disjoint
from every subsequent rejection history. This is an avoidance invariant, not a
stability guarantee for the terminal output from an arbitrary seed. -/
theorem gs_iterate_avoids_stable (n : ℕ) {R₀ : Set (M × W)} {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) (hR₀ : ∀ p ∈ R₀, p ∉ mkt.graphOf ν) :
    ∀ p ∈ mkt.gsStep^[n] R₀, p ∉ mkt.graphOf ν := by
  induction n with
  | zero => exact hR₀
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mkt.gs_step_avoids_stable hν ih

/-- In particular, excluding a single pair cannot propagate a rejection of
any pair in a stable matching that avoids the excluded pair. -/
theorem gs_iterate_singleton_avoids_stable (n : ℕ) {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) {excluded : M × W}
    (hexcluded : excluded ∉ mkt.graphOf ν) :
    ∀ p ∈ mkt.gsStep^[n] ({excluded} : Set (M × W)), p ∉ mkt.graphOf ν := by
  apply mkt.gs_iterate_avoids_stable n hν
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact hexcluded

/-- No pair belonging to a stable matching is ever rejected. -/
theorem gs_rejected_not_mem_stable (n : ℕ) {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) :
    ∀ p ∈ mkt.gsRejected n, p ∉ mkt.graphOf ν :=
  mkt.gs_iterate_avoids_stable n hν (R₀ := ∅) (fun _ hp => False.elim hp)

/-! ## Termination and the terminal matching -/

/-- A terminal proposal round retains every proposal. -/
theorem gs_held_of_terminal {R : Set (M × W)}
    (hR : IsFixedPt mkt.gsStep R) {m : M} {w : W}
    (hp : (m, w) ∈ mkt.gsProposals R) : (m, w) ∈ mkt.gsHeld R := by
  classical
  by_contra hn
  have hmem : (m, w) ∈ mkt.gsStep R := Or.inr ⟨hp, hn⟩
  rw [hR] at hmem
  exact mkt.gs_proposal_not_rejected hp hmem

/-- At a terminal round the held and proposed graphs coincide. -/
theorem gsHeld_eq_gsProposals_of_terminal {R : Set (M × W)}
    (hR : IsFixedPt mkt.gsStep R) : mkt.gsHeld R = mkt.gsProposals R := by
  apply Set.Subset.antisymm
  · exact fun _ hp => hp.1
  · rintro ⟨m, w⟩ hp
    exact mkt.gs_held_of_terminal hR hp

/-- At a terminal round the men's and women's selected partners are inverse
partial maps, hence constitute a classical matching. -/
noncomputable def gsMatchingAt (R : Set (M × W))
    (hR : IsFixedPt mkt.gsStep R) : M ≃. W where
  toFun m := mkt.bestM m Rᶜ
  invFun w := mkt.bestW w (mkt.gsProposals R)
  inv := by
    intro m w
    constructor
    · intro h
      have hp : some w = mkt.bestM m Rᶜ := mkt.gs_bestW_mem h
      exact hp.symm
    · intro h
      exact (mkt.gs_held_of_terminal hR h.symm).2.symm

@[simp] theorem gsMatchingAt_apply (R : Set (M × W))
    (hR : IsFixedPt mkt.gsStep R) (m : M) :
    mkt.gsMatchingAt R hR m = mkt.bestM m Rᶜ := rfl

@[simp] theorem gsMatchingAt_symm_apply (R : Set (M × W))
    (hR : IsFixedPt mkt.gsStep R) (w : W) :
    (mkt.gsMatchingAt R hR).symm w = mkt.bestW w (mkt.gsProposals R) := rfl

theorem graphOf_gsMatchingAt (R : Set (M × W))
    (hR : IsFixedPt mkt.gsStep R) :
    mkt.graphOf (mkt.gsMatchingAt R hR) = mkt.gsProposals R := by
  ext p
  change mkt.bestM p.1 Rᶜ = some p.2 ↔ some p.2 = mkt.bestM p.1 Rᶜ
  exact eq_comm

theorem graphOf_gsMatchingAt_eq_held (R : Set (M × W))
    (hR : IsFixedPt mkt.gsStep R) :
    mkt.graphOf (mkt.gsMatchingAt R hR) = mkt.gsHeld R :=
  (mkt.graphOf_gsMatchingAt R hR).trans
    (mkt.gsHeld_eq_gsProposals_of_terminal hR).symm

/-- A terminal matching reached from a seed uses no pair in that seed. -/
theorem gsMatchingAt_iterate_avoids_seed (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀)) :
    ∀ p ∈ R₀, p ∉ mkt.graphOf (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) := by
  have hsubset : R₀ ⊆ mkt.gsStep^[n] R₀ :=
    Function.monotone_iterate_of_id_le mkt.gs_subset_step (Nat.zero_le n) R₀
  rintro ⟨m, w⟩ hp hmem
  rw [mkt.graphOf_gsMatchingAt] at hmem
  exact mkt.gs_proposal_not_rejected hmem (hsubset hp)

/-- A run from any initial rejection history has a terminal round. -/
theorem gs_exists_terminal_from (R₀ : Set (M × W)) :
    ∃ n, IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀) := by
  obtain ⟨n, hn⟩ :=
    Function.exists_iterate_succ_eq_of_inflationary mkt.gsStep mkt.gs_subset_step R₀
  exact ⟨n, (Function.iterate_succ_apply' mkt.gsStep n R₀).symm.trans hn⟩

/-- Finitely many pairs imply that some rejection round is terminal. The
argument only uses inflationarity, not monotonicity of the rejection map. -/
theorem gs_exists_terminal :
    ∃ n, IsFixedPt mkt.gsStep (mkt.gsRejected n) :=
  mkt.gs_exists_terminal_from ∅

/-- Every blocking pair at a terminal round of a seeded run belongs to the initial history. -/
theorem gsMatchingAt_blockingPair_mem_seed (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀)) {m : M} {w : W}
    (hblock : mkt.IsBlockingPair (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) m w) :
    (m, w) ∈ R₀ := by
  classical
  have hrej : (m, w) ∈ mkt.gsStep^[n] R₀ := by
    by_contra hnot
    let := mkt.prefM m
    have hle : some w ≤ mkt.bestM m (mkt.gsStep^[n] R₀)ᶜ :=
      mkt.le_bestM_of_mem (mkt.some_mem_menuM.mpr hnot)
    exact (not_lt_of_ge hle) hblock.1
  by_contra hseed
  let := mkt.prefW w
  exact (lt_asymm (mkt.gs_iterate_rejected_below_holding n hrej hseed)) hblock.2

/-- A seeded terminal matching is stable in the original market exactly when no
pair in its initial rejection history blocks it. -/
theorem stable_gsMatchingAt_iterate_iff (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀)) :
    mkt.IsStableMatching (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) ↔
      ∀ p ∈ R₀, ¬ mkt.IsBlockingPair (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) p.1 p.2 := by
  constructor
  · intro h p _
    exact h.2.1 p.1 p.2
  · intro h
    refine ⟨⟨fun _ ↦ mkt.none_le_bestM _ _, fun _ ↦ mkt.none_le_bestW _ _⟩, ?_⟩
    apply (mkt.unblocked_iff_no_blockingPair _).mpr
    intro m w hblock
    exact h (m, w) (mkt.gsMatchingAt_blockingPair_mem_seed n R₀ hn hblock) hblock

/-- Every terminal round reached from the empty rejection history gives a
stable matching. This proof uses the classical holding invariant. -/
theorem stable_gsMatchingAt (n : ℕ)
    (hn : IsFixedPt mkt.gsStep (mkt.gsRejected n)) :
    mkt.IsStableMatching (mkt.gsMatchingAt (mkt.gsRejected n) hn) :=
  (mkt.stable_gsMatchingAt_iterate_iff n ∅ hn).2 (by simp)

/-- In a seeded terminal round, every man weakly prefers his assignment to his
assignment in any stable matching that avoids the seed. -/
theorem menWeaklyPrefer_gsMatchingAt_iterate (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀))
    {ν : M ≃. W} (hν : mkt.IsStableMatching ν) (hR₀ : ∀ p ∈ R₀, p ∉ mkt.graphOf ν) :
    mkt.MenWeaklyPrefer (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) ν :=
  mkt.gs_assignment_le_proposal (mkt.gs_iterate_avoids_stable n hν hR₀)

/-- Extend a rejection seed by adding each pair `(m', w)` for which `w` ranks `m'` at or below
`m`. -/
def gsRefineSeed (R₀ : Set (M × W)) (m : M) (w : W) : Set (M × W) :=
  R₀ ∪ {p | p.2 = w ∧ mkt.leW w (some p.1) (some m)}

omit [Fintype M] [Fintype W] in
private theorem receiver_prefers_compatible_stable
    {μ ν : M ≃. W} (hν : mkt.IsStableMatching ν) (hdom : mkt.MenWeaklyPrefer μ ν)
    {m : M} {w : W} (hblock : mkt.IsBlockingPair μ m w) :
    mkt.ltW w (some m) (ν.symm w) := by
  let := mkt.prefM m
  let := mkt.prefW w
  have hm : mkt.ltM m (ν m) (some w) := lt_of_le_of_lt (hdom m) hblock.1
  have hw : mkt.leW w (some m) (ν.symm w) :=
    le_of_not_gt fun hw ↦ hν.2.1 m w ⟨hm, hw⟩
  apply lt_of_le_of_ne hw
  intro heq
  have hpartner : ν m = some w :=
    mkt.mem_graphOf.mp (mkt.mem_graphOf_symm.mpr heq.symm)
  change ν m < some w at hm
  rw [hpartner] at hm
  exact (lt_irrefl _) hm

/-- At a terminal blocking pair, a stable matching of the original market avoids the refined seed
exactly when it avoids the initial seed. -/
theorem gsRefineSeed_avoids_stable_iff (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀)) {m : M} {w : W}
    (hblock : mkt.IsBlockingPair (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) m w)
    {ν : M ≃. W} (hν : mkt.IsStableMatching ν) :
    (∀ p ∈ mkt.gsRefineSeed R₀ m w, p ∉ mkt.graphOf ν) ↔
      ∀ p ∈ R₀, p ∉ mkt.graphOf ν := by
  constructor
  · exact fun h p hp ↦ h p (Or.inl hp)
  · intro h
    have hdom := mkt.menWeaklyPrefer_gsMatchingAt_iterate n R₀ hn hν h
    have hbetter := mkt.receiver_prefers_compatible_stable hν hdom hblock
    rintro ⟨m', w'⟩ (hp | ⟨(hw' : w' = w), hle⟩) hmem
    · exact h (m', w') hp hmem
    · subst w'
      let := mkt.prefW w
      change some m' ≤ some m at hle
      change some m < ν.symm w at hbetter
      rw [mkt.mem_graphOf_symm.mp hmem] at hbetter
      exact (not_lt_of_ge hle) hbetter

/-- At a terminal blocking pair with a matched receiver, refinement strictly enlarges the seed
by adding the receiver's current pair. -/
theorem ssubset_gsRefineSeed_of_blockingPair (n : ℕ) (R₀ : Set (M × W))
    (hn : IsFixedPt mkt.gsStep (mkt.gsStep^[n] R₀)) {m m' : M} {w : W}
    (hblock : mkt.IsBlockingPair (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn) m w)
    (hpartner : (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn).symm w = some m') :
    R₀ ⊂ mkt.gsRefineSeed R₀ m w := by
  apply Set.ssubset_iff_exists.mpr
  refine ⟨Set.subset_union_left, (m', w), Or.inr ⟨rfl, ?_⟩, ?_⟩
  · let := mkt.prefW w
    have hw := hblock.2
    change (mkt.gsMatchingAt (mkt.gsStep^[n] R₀) hn).symm w < some m at hw
    rw [hpartner] at hw
    exact le_of_lt hw
  · exact fun hp ↦
      mkt.gsMatchingAt_iterate_avoids_seed n R₀ hn (m', w) hp
        (mkt.mem_graphOf_symm.mpr hpartner)

/-- The classical first-rejection invariant yields man-optimality. -/
theorem gsMatchingAt_manOptimal (n : ℕ)
    (hn : IsFixedPt mkt.gsStep (mkt.gsRejected n))
    {ν : M ≃. W} (hν : mkt.IsStableMatching ν) (m : M) :
    mkt.leM m (ν m) (mkt.gsMatchingAt (mkt.gsRejected n) hn m) :=
  mkt.menWeaklyPrefer_gsMatchingAt_iterate n ∅ hn hν (by simp) m

/-- Intrinsic classical correctness of any reached terminal state. -/
theorem isManOptimal_gsMatchingAt (n : ℕ)
    (hn : IsFixedPt mkt.gsStep (mkt.gsRejected n)) :
    mkt.IsManOptimal (mkt.gsMatchingAt (mkt.gsRejected n) hn) :=
  ⟨mkt.stable_gsMatchingAt n hn,
    fun _ν hν m => mkt.gsMatchingAt_manOptimal n hn hν m⟩

/-- The classical correctness proof makes the choice of terminal round irrelevant. -/
theorem gsMatchingAt_eq_gsMatchingAt (n k : ℕ)
    (hn : IsFixedPt mkt.gsStep (mkt.gsRejected n))
    (hk : IsFixedPt mkt.gsStep (mkt.gsRejected k)) :
    mkt.gsMatchingAt (mkt.gsRejected n) hn =
      mkt.gsMatchingAt (mkt.gsRejected k) hk :=
  IsManOptimal.unique mkt
    (mkt.isManOptimal_gsMatchingAt n hn) (mkt.isManOptimal_gsMatchingAt k hk)

/-- Classical optimality identifies each terminal output with the contracts
construction of the man-optimal stable matching. -/
theorem gsMatchingAt_eq_manOptimalMatching (n : ℕ)
    (hn : IsFixedPt mkt.gsStep (mkt.gsRejected n)) :
    mkt.gsMatchingAt (mkt.gsRejected n) hn = mkt.manOptimalMatching :=
  IsManOptimal.unique mkt
    (mkt.isManOptimal_gsMatchingAt n hn) mkt.isManOptimal_manOptimalMatching

/-- A uniform bound on simultaneous rejection updates: each nonstationary
update adds a previously unrejected pair. This is a fuel bound for the state
iteration, not a running-time bound or a count of individual proposals. -/
def galeShapleyRoundBound (_mkt : MarriageMarket M W) : ℕ := Fintype.card (M × W)

theorem galeShapleyRoundBound_terminal :
    IsFixedPt mkt.gsStep (mkt.gsRejected mkt.galeShapleyRoundBound) := by
  exact Function.isFixedPt_iterate_card_of_inflationary mkt.gsStep mkt.gs_subset_step

/-- The output of the classical man-proposing Gale–Shapley algorithm. -/
noncomputable def galeShapley : M ≃. W :=
  mkt.gsMatchingAt (mkt.gsRejected mkt.galeShapleyRoundBound) mkt.galeShapleyRoundBound_terminal

theorem stable_galeShapley : mkt.IsStableMatching mkt.galeShapley :=
  mkt.stable_gsMatchingAt mkt.galeShapleyRoundBound mkt.galeShapleyRoundBound_terminal

theorem galeShapley_manOptimal {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) (m : M) :
    mkt.leM m (ν m) (mkt.galeShapley m) :=
  mkt.gsMatchingAt_manOptimal mkt.galeShapleyRoundBound mkt.galeShapleyRoundBound_terminal hν m

theorem isManOptimal_galeShapley : mkt.IsManOptimal mkt.galeShapley :=
  mkt.isManOptimal_gsMatchingAt mkt.galeShapleyRoundBound mkt.galeShapleyRoundBound_terminal

/-- Opposition of interests gives the receiving side's intrinsic extremal property. -/
theorem isWomanPessimal_galeShapley : mkt.IsWomanPessimal mkt.galeShapley :=
  (mkt.isManOptimal_iff_isWomanPessimal _).mp mkt.isManOptimal_galeShapley

theorem galeShapley_womanPessimal {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) (w : W) :
    mkt.leW w (mkt.galeShapley.symm w) (ν.symm w) :=
  mkt.isWomanPessimal_galeShapley.2 ν hν w

/-- The classical and contracts proofs compute the same man-optimal matching. -/
theorem galeShapley_eq_manOptimalMatching :
    mkt.galeShapley = mkt.manOptimalMatching :=
  mkt.gsMatchingAt_eq_manOptimalMatching
    mkt.galeShapleyRoundBound mkt.galeShapleyRoundBound_terminal

/-- At the uniform round bound, the proposal graph is the contracts
seller-optimal outcome. This is an equality of terminal outcomes; it does not
assert that the classical and generalized iterations coincide round by round. -/
theorem gs_terminal_proposals_eq_sellerOptimal :
    mkt.gsProposals (mkt.gsRejected mkt.galeShapleyRoundBound) =
      mkt.toContractsMarket.sellerOptimal
        mkt.substitutable_toContractsMarket mkt.consistent_toContractsMarket := by
  calc mkt.gsProposals (mkt.gsRejected mkt.galeShapleyRoundBound)
      = mkt.graphOf mkt.galeShapley :=
          (mkt.graphOf_gsMatchingAt _ mkt.galeShapleyRoundBound_terminal).symm
    _ = mkt.graphOf mkt.manOptimalMatching :=
      congrArg mkt.graphOf mkt.galeShapley_eq_manOptimalMatching
    _ = _ := mkt.graphOf_manOptimalMatching

/-- The named output of the classical algorithm agrees with the generalized
deferred-acceptance endpoint supplied by the marriage instance. -/
theorem galeShapley_eq_deferredAcceptance :
    mkt.galeShapley = mkt.deferredAcceptance :=
  mkt.galeShapley_eq_manOptimalMatching

/-- The generalized iteration eventually has the classical algorithm's
terminal graph as its outcome. No equality of intermediate rounds is needed. -/
theorem exists_generalized_round_eq_galeShapley :
    ∃ n, mkt.deferredAcceptanceOutcome n = mkt.graphOf mkt.galeShapley := by
  rw [mkt.galeShapley_eq_deferredAcceptance]
  exact mkt.exists_deferredAcceptanceOutcome_eq_graph

/-- Woman-proposing Gale–Shapley is the same proposal algorithm with the two
sides exchanged, then reversed to an `M ≃. W` matching. -/
noncomputable def womanGaleShapley : M ≃. W :=
  mkt.symm.galeShapley.symm

/-- Stability follows by exchanging sides in the classical proposal proof. -/
theorem stable_womanGaleShapley : mkt.IsStableMatching mkt.womanGaleShapley := by
  apply (mkt.isStableMatching_symm mkt.womanGaleShapley).mp
  simpa only [womanGaleShapley, PEquiv.symm_symm] using
    mkt.symm.stable_galeShapley

/-- The exchanged first-rejection proof gives woman-optimality directly. -/
theorem womanGaleShapley_womanOptimal {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) (w : W) :
    mkt.leW w (ν.symm w) (mkt.womanGaleShapley.symm w) := by
  simpa only [womanGaleShapley, PEquiv.symm_symm, leM_symm] using
    mkt.symm.galeShapley_manOptimal ((mkt.isStableMatching_symm ν).mpr hν) w

theorem isWomanOptimal_womanGaleShapley :
    mkt.IsWomanOptimal mkt.womanGaleShapley :=
  ⟨mkt.stable_womanGaleShapley, fun _ν hν w => mkt.womanGaleShapley_womanOptimal hν w⟩

theorem isManPessimal_womanGaleShapley :
    mkt.IsManPessimal mkt.womanGaleShapley :=
  (mkt.isWomanOptimal_iff_isManPessimal _).mp mkt.isWomanOptimal_womanGaleShapley

theorem womanGaleShapley_manPessimal {ν : M ≃. W}
    (hν : mkt.IsStableMatching ν) (m : M) :
    mkt.leM m (mkt.womanGaleShapley m) (ν m) :=
  mkt.isManPessimal_womanGaleShapley.2 ν hν m

/-- Intrinsic classical optimality identifies the generalized endpoint. -/
theorem womanGaleShapley_eq_womanOptimalMatching :
    mkt.womanGaleShapley = mkt.womanOptimalMatching :=
  IsWomanOptimal.unique mkt
    mkt.isWomanOptimal_womanGaleShapley mkt.isWomanOptimal_womanOptimalMatching

/-- The woman-proposing classical algorithm agrees with its generalized
deferred-acceptance endpoint. -/
theorem womanGaleShapley_eq_womanProposingDeferredAcceptance :
    mkt.womanGaleShapley = mkt.womanProposingDeferredAcceptance :=
  mkt.womanGaleShapley_eq_womanOptimalMatching

/-- The buyer-proposing generalized iteration eventually carries the graph
computed by the woman-proposing classical algorithm. -/
theorem exists_generalized_woman_round_eq_womanGaleShapley :
    ∃ n, mkt.womanProposingDeferredAcceptanceOutcome n =
      mkt.graphOf mkt.womanGaleShapley := by
  rw [mkt.womanGaleShapley_eq_womanOptimalMatching]
  exact mkt.exists_womanProposingDeferredAcceptanceOutcome_eq_graph

theorem galeShapley_eq_womanPessimalMatching :
    mkt.galeShapley = mkt.womanPessimalMatching :=
  mkt.galeShapley_eq_manOptimalMatching.trans
    mkt.manOptimalMatching_eq_womanPessimalMatching

theorem womanGaleShapley_eq_manPessimalMatching :
    mkt.womanGaleShapley = mkt.manPessimalMatching :=
  mkt.womanGaleShapley_eq_womanOptimalMatching.trans
    mkt.womanOptimalMatching_eq_manPessimalMatching

end MarriageMarket

end MathEconLib.Matching
