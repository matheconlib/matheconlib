/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Classical.Marriage.DeferredAcceptanceComputable
public import MathEconLib.Matching.Classical.Marriage.IncompleteRankPreferences
public import MathEconLib.Matching.Classical.Marriage.RankPreferencesDA

/-!
# Deferred acceptance with incomplete acceptable lists

Optional ranks feed directly into the existing executable proposer DA. Its stability and
proposer optimality apply without universal acceptability. Full matching of the shorter side
is ensured here by the explicit `NoUnacceptablePartners` assumption; balance alone does not suffice.
The complete-profile embedding preserves the market, hence also the DA outcome and its ranks.
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket.IncompleteRankProfile

variable {m n : ℕ}

/-- Individual rationality bounds every proposer's assignment by their own outside rank. -/
theorem rank_le_outside_of_individuallyRational (p : IncompleteRankProfile m n)
    {μ : Fin m ≃. Fin n} (hμ : p.toMarriageMarket.IndividuallyRationalM μ) (i : Fin m) :
    (p.manRank i).rank (μ i) ≤ (p.manRank i).rank none :=
  hμ i

/-- Stable outcomes, in particular DA, never assign an unacceptable partner. -/
theorem rank_le_outside_galeShapleyComputable (p : IncompleteRankProfile m n) (i : Fin m) :
    (p.manRank i).rank (p.toMarriageMarket.galeShapleyComputable i) ≤
      (p.manRank i).rank none :=
  p.rank_le_outside_of_individuallyRational
    p.toMarriageMarket.stable_galeShapleyComputable.1.1 i

/-- The shorter proposer side is fully matched under universal mutual acceptability. -/
theorem isSome_galeShapleyComputable_of_le (p : IncompleteRankProfile m n) (h : m ≤ n)
    (hA : p.toMarriageMarket.NoUnacceptablePartners) (i : Fin m) :
    (p.toMarriageMarket.galeShapleyComputable i).isSome :=
  Unblocked.isSome_of_card_le p.toMarriageMarket
    p.toMarriageMarket.stable_galeShapleyComputable.2 (by simpa using h) hA i

/-- The shorter receiver side is fully matched under universal mutual acceptability. -/
theorem isSome_symm_galeShapleyComputable_of_le (p : IncompleteRankProfile m n) (h : n ≤ m)
    (hA : p.toMarriageMarket.NoUnacceptablePartners) (j : Fin n) :
    (p.toMarriageMarket.galeShapleyComputable.symm j).isSome :=
  Unblocked.isSome_of_card_le p.toMarriageMarket.symm
    ((p.toMarriageMarket.isStableMatching_symm _).mpr
      p.toMarriageMarket.stable_galeShapleyComputable).2 (by simpa using h) hA.symm j

/-- Proposer DA minimizes average ordinal position among stable outcomes, even with
unmatched agents and profile-dependent outside ranks. -/
theorem averageProposerRank_galeShapleyComputable_le (p : IncompleteRankProfile m n)
    {ν : Fin m ≃. Fin n} (hν : p.toMarriageMarket.IsStableMatching ν) :
    p.averageProposerRank p.toMarriageMarket.galeShapleyComputable ≤ p.averageProposerRank ν :=
  p.averageProposerRank_le (p.toMarriageMarket.galeShapleyComputable_manOptimal hν)

private theorem card_of_rank_prefix (r : OptionalRanking n) (outcome : Option (Fin n))
    (hIR : r.rank outcome ≤ r.rank none) (s : Finset (Fin n))
    (hs : ∀ w, w ∈ s ↔ r.rank (some w) < r.rank none ∧ r.rank (some w) ≤ r.rank outcome) :
    s.card = r.rank outcome - (if outcome.isNone then 1 else 0) := by
  cases outcome with
  | none =>
    have hs' : s = Finset.univ.filter (fun w ↦ r.rank (some w) < r.rank none) := by
      ext w
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun h ↦ ⟨h, h.le⟩⟩
    have hrank := r.rank_none_eq_card_acceptable_add_one
    rw [← hs'] at hrank
    simp [hrank]
  | some v =>
    have hlt : r.rank (some v) < r.rank none :=
      lt_of_le_of_ne hIR (fun h ↦ Option.some_ne_none v (r.rank_injective h))
    let e : Fin n ↪ Option (Fin n) := ⟨some, fun _ _ h ↦ Option.some.inj h⟩
    let better := Finset.univ.filter (fun a ↦ r.rank a < r.rank (some v))
    have hs' : s.map e = insert (some v) better := by
      ext a
      cases a with
      | none => simp [Finset.mem_map, e, better, not_lt_of_ge hIR]
      | some w =>
        change e w ∈ s.map e ↔ _
        rw [Finset.mem_map', hs, and_iff_right_of_imp (fun h ↦ h.trans_lt hlt)]
        simp [better, le_iff_eq_or_lt, r.rank_injective.eq_iff]
    have hv : some v ∉ better := by simp [better]
    rw [← Finset.card_map e, hs', Finset.card_insert_of_notMem hv]
    simpa using (r.rank_eq_card_lt_add_one (some v)).symm

/-- A matched proposer makes as many distinct proposals as their assigned one-based rank.
An unmatched proposer makes one proposal to each receiver above the outside option. -/
theorem card_partnersMFinset_galeShapleyProposalsFinset (p : IncompleteRankProfile m n)
    (i : Fin m) :
    (partnersMFinset i p.toMarriageMarket.galeShapleyProposalsFinset).card =
      (p.manRank i).rank (p.toMarriageMarket.galeShapleyComputable i) -
        (if (p.toMarriageMarket.galeShapleyComputable i).isNone then 1 else 0) := by
  apply card_of_rank_prefix _ _ (p.rank_le_outside_galeShapleyComputable i)
  intro w
  rw [mem_partnersMFinset, p.toMarriageMarket.mem_galeShapleyProposalsFinset_iff,
    toMarriageMarket_acceptableM, toMarriageMarket_leM]

end MathEconLib.Matching.MarriageMarket.IncompleteRankProfile

namespace MathEconLib.Matching.MarriageMarket.RankProfile

variable {m n : ℕ}

/-- With complete rankings and no more proposers than receivers, the number of distinct
DA proposals is the total one-based proposer rank. -/
theorem card_galeShapleyProposalsFinset_eq_totalProposerRank (p : RankProfile m n)
    (h : m ≤ n) :
    p.toMarriageMarket.galeShapleyProposalsFinset.card =
      p.totalProposerRank p.toMarriageMarket.galeShapleyComputable := by
  rw [p.toMarriageMarket.card_galeShapleyProposalsFinset_eq_sum, totalProposerRank]
  apply Finset.sum_congr rfl
  intro i _
  have hmatched := p.isSome_galeShapleyComputable_of_le h i
  have hrank := p.toIncomplete.card_partnersMFinset_galeShapleyProposalsFinset i
  rw [toIncomplete_toMarriageMarket] at hrank
  cases hi : p.toMarriageMarket.galeShapleyComputable i with
  | none => simp [hi] at hmatched
  | some w => simpa [toIncomplete, hi] using hrank

end MathEconLib.Matching.MarriageMarket.RankProfile
