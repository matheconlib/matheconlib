/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.InformationStability
public import MathEconLib.Matching.Classical.Marriage.RankPreferences

/-!
# A strict information-feasibility example in the native marriage model

Two balanced two-person rank profiles have mutually first-ranked partners,
but the pairs are reversed across states. Each has a unique stable matching
even among partial matchings. Full revelation implements the exact matching;
no pooled public matching survives both states.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Matching.MarriageMarket
open MathEconLib.Matching.MarriageMarket.InformationStability

namespace MathEconLibTest.Matching.InformationStability

/-- When the intended partner is mutually top-ranked, stability forces
the intended pair; no population completeness assumption is necessary. -/
theorem mutual_top_forces {M W : Type*} (market : MathEconLib.Matching.MarriageMarket M W)
    (e : M ≃ W)
    (hm : ∀ m o, o ≠ some (e m) → market.ltM m o (some (e m)))
    (hw : ∀ w o, o ≠ some (e.symm w) → market.ltW w o (some (e.symm w)))
    {μ : M ≃. W} (h : market.IsStableMatching μ) : μ = e.toPEquiv := by
  apply PEquiv.ext
  intro m
  change μ m = some (e m)
  by_contra hne
  have hwne : μ.symm (e m) ≠ some m := fun he => hne (μ.eq_some_iff.mp he)
  have hwlt := hw (e m) (μ.symm (e m)) (by simpa using hwne)
  have hw' : market.BlocksW μ (e m) m := by
    unfold MathEconLib.Matching.MarriageMarket.BlocksW
    simpa only [Equiv.symm_apply_apply] using hwlt
  exact h.2.1 m (e m) ⟨hm m (μ m) hne, hw'⟩

/-- Each agent ranks the partner prescribed by the permutation first. -/
def topProfile (e : Equiv.Perm (Fin 2)) : RankProfile 2 2 where
  manRank i := Equiv.swap (e i) 0
  womanRank j := Equiv.swap (e.symm j) 0

private theorem swap_rank_top (p : Fin 2) (o : Option (Fin 2)) (hne : o ≠ some p) :
    RankProfile.rank (Equiv.swap p 0) (some p) <
      RankProfile.rank (Equiv.swap p 0) o := by
  have ht : RankProfile.rank (Equiv.swap p 0) (some p) = 1 := by simp
  have hp := RankProfile.rank_pos (Equiv.swap p 0) o
  have hk : RankProfile.rank (Equiv.swap p 0) o ≠
      RankProfile.rank (Equiv.swap p 0) (some p) :=
    fun he => hne (RankProfile.rank_injective _ he)
  omega

/-- This proves the entire stable set, not just the output of one algorithm. -/
theorem topProfile_unique (e : Equiv.Perm (Fin 2)) (μ : Fin 2 ≃. Fin 2) :
    (topProfile e).toMarriageMarket.IsStableMatching μ ↔ μ = e.toPEquiv := by
  have hforce {ν : Fin 2 ≃. Fin 2}
      (h : (topProfile e).toMarriageMarket.IsStableMatching ν) : ν = e.toPEquiv := by
    apply mutual_top_forces _ e _ _ h
    · intro m o ho
      exact ((topProfile e).toMarriageMarket_ltM m o (some (e m))).mpr
        (swap_rank_top (e m) o ho)
    · intro w o ho
      exact ((topProfile e).toMarriageMarket_ltW w o (some (e.symm w))).mpr
        (swap_rank_top (e.symm w) o ho)
  constructor
  · exact hforce
  · intro he
    obtain ⟨ν, hν⟩ := (topProfile e).toMarriageMarket.exists_stableMatching
    rw [he, ← hforce hν]
    exact hν

/-- Identity in state false; the other permutation in state true. -/
def scenarioPerm (ω : Bool) : Equiv.Perm (Fin 2) :=
  if ω then Equiv.swap 0 1 else Equiv.refl _

def scenarios (ω : Bool) : MathEconLib.Matching.MarriageMarket (Fin 2) (Fin 2) :=
  (topProfile (scenarioPerm ω)).toMarriageMarket

def revealedMatch (ω : Bool) : Fin 2 ≃. Fin 2 := (scenarioPerm ω).toPEquiv

/-- Both scenario probabilities are one half under the uniform prior. -/
theorem uniform_bool_positive (ω : Bool) : 0 < (FinDist.uniform (α := Bool)).pmf ω := by
  rw [FinDist.uniform_pmf]
  norm_num

/-- The explicit report-dependent assignment is stable at each state. -/
theorem revealedMatch_stable :
    ReportStable scenarios (FinDist.uniform (α := Bool)) id revealedMatch := by
  intro ω _
  exact (topProfile_unique (scenarioPerm ω) (revealedMatch ω)).mpr rfl

/-- The native executable Gale–Shapley algorithm attains exactly those
matching endpoints, not merely some stable assignment. -/
theorem revealedDA_exact (ω : Bool) :
    (scenarios ω).galeShapleyComputable = revealedMatch ω :=
  (topProfile_unique (scenarioPerm ω) ((scenarios ω).galeShapleyComputable)).mp
    (scenarios ω).stable_galeShapleyComputable

/-- A pooled fixed matching cannot be stable in both strictly positive states. -/
theorem no_pooled_stable (μ : Fin 2 ≃. Fin 2) :
    ¬ PooledStable scenarios (FinDist.uniform (α := Bool)) μ := by
  intro h
  have h₀ := (topProfile_unique (scenarioPerm false) μ).mp
    (h false (uniform_bool_positive false))
  have h₁ := (topProfile_unique (scenarioPerm true) μ).mp
    (h true (uniform_bool_positive true))
  have he := congrArg (fun ν : Fin 2 ≃. Fin 2 => ν 0) (h₀.symm.trans h₁)
  change some (0 : Fin 2) = some 1 at he
  exact (by decide : some (0 : Fin 2) ≠ some 1) he

/-- A single report, which hides the distinction, admits no policy. -/
theorem pooled_report_impossible :
    ¬ ∃ policy : Unit → Fin 2 ≃. Fin 2,
      ReportStable scenarios (FinDist.uniform (α := Bool)) (fun _ => ()) policy := by
  rintro ⟨policy, h⟩
  exact no_pooled_stable (policy ()) h

/-- The zero-mass state imposes no ex post constraint. Changing the prior
to concentrate on false restores pooled feasibility. -/
theorem zero_mass_state_ignored :
    PooledStable scenarios (FinDist.pure false) (revealedMatch false) := by
  intro ω hp
  cases ω
  · exact (topProfile_unique _ _).mpr rfl
  · rw [FinDist.pure_pmf_of_ne (by decide : false ≠ true)] at hp
    exact (lt_irrefl _ hp).elim

end MathEconLibTest.Matching.InformationStability
