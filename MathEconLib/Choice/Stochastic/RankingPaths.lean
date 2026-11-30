/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.PathScores
public import MathEconLib.Choice.Stochastic.Flow
public import MathEconLib.Choice.Stochastic.FlowScores

/-!
# Complete rankings as paths in the subset deletion graph

The nodes are remaining alternative sets. Every edge removes exactly one
member, and the only terminal node is the empty set. The graph paths and the
best-to-worst ranking lists have the same valid-edge incidence vectors. This
discharges both coverage premises of the generic path-potential H/V theorem.

## References and provenance

Samuel Fiorini (2004), *A short proof of a theorem of Falmagne*,
Journal of Mathematical Psychology **48**(1), 80–82.
[DOI: 10.1016/j.jmp.2003.11.003](https://doi.org/10.1016/j.jmp.2003.11.003).

Ported from Victor H. Aguiar's Apache-2.0 development, module `SubsetRankingPaths`.
The subset-flow and ranking-edge identities reuse the attributed
`EconomicsNextProof` development of Arthur Freitas Ramos, David Barros Hulak,
and Ruy Jose Guerra Barretto de Queiroz.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Choice.Stochastic.RankingPaths

open BigOperators MathEconLib.Probability
open PathScores RandomUtility.Flow
open EconomicsNextProof

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Remove one remaining alternative at each step. -/
def deletionGraph : RankedGraph (Finset X) where
  next S := S.image S.erase
  rank S := S.card
  decreases S T h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_erase_lt_of_mem hx

omit [Fintype X] in
lemma terminal_iff (S : Finset X) : (deletionGraph (X := X)).next S = ∅ ↔ S = ∅ := by
  simp [deletionGraph]

/-- The incidence vector of a transition, indexed by actual lattice edges. -/
def stepVector (S T : Finset X) (e : Edge X) : ℝ :=
  if e.1.2 = S ∧ T = S.erase e.1.1 then 1 else 0

omit [Fintype X] in
lemma stepVector_erase (S : Finset X) (x : X) (hx : x ∈ S) (e : Edge X) :
    stepVector S (S.erase x) e = Falmagne.unitEdge x S e.1.1 e.1.2 := by
  have h : (e.1.2 = S ∧ S.erase x = S.erase e.1.1) ↔
      (e.1.1 = x ∧ e.1.2 = S) := by
    constructor
    · rintro ⟨hS, he⟩
      exact ⟨((Finset.erase_inj S hx).mp he).symm, hS⟩
    · rintro ⟨he, hS⟩
      simp [he, hS]
  simp only [stepVector, Falmagne.unitEdge, h]

/-- A genuine deletion step contributes precisely its own edge score. -/
lemma dot_stepVector (w : Edge X → ℝ) (S : Finset X) (x : X) (hx : x ∈ S) :
    FiniteMixture.dot w (stepVector S (S.erase x)) = w ⟨(x, S), hx⟩ := by
  classical
  have hv : stepVector S (S.erase x) =
      fun e : Edge X => if e = ⟨(x, S), hx⟩ then 1 else 0 := by
    funext e
    rw [stepVector_erase S x hx]
    simp [Falmagne.unitEdge, Subtype.ext_iff, Prod.ext_iff]
  simp [FiniteMixture.dot, hv, mul_ite]

/-- The generic potential condition is exactly the usual subset-deletion
inequalities, with a single boundary condition at the empty set. -/
lemma potential_iff (w : Edge X → ℝ) (p : Finset X → ℝ) :
    IsPotential deletionGraph (fun S T => FiniteMixture.dot w (stepVector S T)) p ↔
      0 ≤ p ∅ ∧ ∀ (S : Finset X) (x : X) (hx : x ∈ S),
        w ⟨(x, S), hx⟩ + p (S.erase x) ≤ p S := by
  constructor
  · intro hp
    refine ⟨hp.1 ∅ ((terminal_iff ∅).mpr rfl), ?_⟩
    intro S x hx
    have h := hp.2 S (S.erase x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simpa only [dot_stepVector w S x hx] using h
  · rintro ⟨h0, hstep⟩
    constructor
    · intro S hS
      rw [(terminal_iff S).mp hS]
      exact h0
    · intro S T hT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
      change FiniteMixture.dot w (stepVector S (S.erase x)) + p (S.erase x) ≤ p S
      rw [dot_stepVector w S x hx]
      exact hstep S x hx

omit [Fintype X] in
/-- Each ordering of a subset determines a complete deletion path, with the
same edge counts as the existing list-based flow representation. -/
theorem list_has_path (l : List X) (hn : l.Nodup) (S : Finset X)
    (hS : l.toFinset = S) :
    ∃ q : Path (deletionGraph (X := X)) S,
      pathVector deletionGraph stepVector q =
        fun e : Edge X => Falmagne.pathFlow l e.1.1 e.1.2 := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := hS.symm
    subst S
    refine ⟨Path.stop ∅ ((terminal_iff ∅).mpr rfl), ?_⟩
    rfl
  | cons x l ih =>
    obtain ⟨hxn, hln⟩ := List.nodup_cons.mp hn
    have hx : x ∈ S := by rw [← hS]; simp
    have hl : l.toFinset = S.erase x := by
      rw [← hS, List.toFinset_cons, Finset.erase_insert]
      simp [hxn]
    obtain ⟨tail, htail⟩ := ih hln (S.erase x) hl
    have hm : S.erase x ∈ (deletionGraph (X := X)).next S :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    refine ⟨Path.step hm tail, ?_⟩
    funext e
    change stepVector S (S.erase x) e + pathVector deletionGraph stepVector tail e = _
    rw [stepVector_erase S x hx, htail, Falmagne.pathFlow, hS]

omit [Fintype X] in
/-- Every complete deletion path lists every remaining alternative exactly
once. No additional terminal paths or partial rankings enter the dictionary. -/
theorem path_has_list {S : Finset X} (q : Path (deletionGraph (X := X)) S) :
    ∃ l : List X, l.Nodup ∧ l.toFinset = S ∧
      pathVector deletionGraph stepVector q =
        fun e : Edge X => Falmagne.pathFlow l e.1.1 e.1.2 := by
  induction q with
  | stop S h =>
    have he : S = ∅ := (terminal_iff S).mp h
    refine ⟨[], by simp, by simpa using he.symm, ?_⟩
    rfl
  | @step S T h tail ih =>
    change T ∈ S.image S.erase at h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l, hn, hl, htail⟩ := ih
    have hxn : x ∉ l := by
      rw [← List.mem_toFinset, hl]
      simp
    have hs : (x :: l).toFinset = S := by
      simp [hl, Finset.insert_erase hx]
    refine ⟨x :: l, List.nodup_cons.mpr ⟨hxn, hn⟩, hs, ?_⟩
    funext e
    change stepVector S (S.erase x) e + pathVector deletionGraph stepVector tail e = _
    rw [stepVector_erase S x hx, htail, Falmagne.pathFlow, hs]

/-- First coverage direction: every ranking edge vector is a complete source
path vector. -/
theorem ranking_to_path (r : Ranking.Order X) :
    ∃ q : Path (deletionGraph (X := X)) Finset.univ,
      edgeVertex r = pathVector deletionGraph stepVector q := by
  obtain ⟨q, hq⟩ := list_has_path r.1 r.2.1 Finset.univ r.2.2
  refine ⟨q, ?_⟩
  rw [hq]
  funext e
  exact (Falmagne.pathFlow_eq_rankingEdge r.2).symm

/-- Second coverage direction: every complete source path has the edge vector
of a complete strict ranking. -/
theorem path_to_ranking (q : Path (deletionGraph (X := X)) Finset.univ) :
    ∃ r : Ranking.Order X,
      edgeVertex r = pathVector deletionGraph stepVector q := by
  obtain ⟨l, hn, hl, hq⟩ := path_has_list q
  refine ⟨⟨l, hn, hl⟩, ?_⟩
  rw [hq]
  funext e
  exact (Falmagne.pathFlow_eq_rankingEdge ⟨hn, hl⟩).symm

/-- Exact edge-vector H/V characterization by potentials on remaining sets.
All dictionary/path representation obligations are discharged above. -/
theorem edgeMixture_iff_potentials (observed : Edge X → ℝ) :
    FiniteMixture.IsMixture edgeVertex observed ↔
      ∀ (w : Edge X → ℝ) (p : Finset X → ℝ),
        IsPotential deletionGraph
          (fun S T => FiniteMixture.dot w (stepVector S T)) p →
        FiniteMixture.dot w observed ≤ p Finset.univ := by
  exact isMixture_iff_pathPotentials deletionGraph Finset.univ stepVector edgeVertex
    observed ranking_to_path path_to_ranking

/-- A fully explicit score test on actual subset edges. The potential can be
any function satisfying the displayed local inequalities. -/
theorem edgeMixture_iff_local_potentials (observed : Edge X → ℝ) :
    FiniteMixture.IsMixture edgeVertex observed ↔
      ∀ (w : Edge X → ℝ) (p : Finset X → ℝ),
        (0 ≤ p ∅ ∧ ∀ (S : Finset X) (x : X) (hx : x ∈ S),
          w ⟨(x, S), hx⟩ + p (S.erase x) ≤ p S) →
        FiniteMixture.dot w observed ≤ p Finset.univ := by
  rw [edgeMixture_iff_potentials]
  simp_rw [potential_iff]

/-- The same local potential test characterizes nonnegative normalized subset
flows, by composing the already proved flow-mixture equivalence. -/
theorem unitFlow_iff_local_potentials [Nonempty X] (flow : X → Finset X → ℝ) :
    IsUnitFlow flow ↔
      ∀ (w : Edge X → ℝ) (p : Finset X → ℝ),
        (0 ≤ p ∅ ∧ ∀ (S : Finset X) (x : X) (hx : x ∈ S),
          w ⟨(x, S), hx⟩ + p (S.erase x) ≤ p S) →
        FiniteMixture.dot w (edgeVector flow) ≤ p Finset.univ := by
  rw [isUnitFlow_iff_edgeMixture, edgeMixture_iff_local_potentials]

open scoped Classical in
/-- Actual partial-menu random utility is characterized by subset Bellman
values. Each observed score is transposed through the menu-edge incidence
matrix; no score is assigned independently to unobserved menu choices. -/
theorem commonMixture_iff_bellman {D : Set (Menus.Menu X)}
    (observed : Menus.Rule D) :
    Menus.IsCommonMixture (Ranking.choose (X := X)) observed ↔
      ∀ w : Scores.Coordinate D → ℝ,
        FiniteMixture.dot w (Scores.vector observed) ≤
          bellman deletionGraph
            (fun S T => FiniteMixture.dot
              (fun e => ∑ j, w j * FlowScores.incidence j e)
              (stepVector S T)) Finset.univ := by
  classical
  have hscore := FlowScores.commonMixture_iff_edgeScores
    (fun r : Ranking.Order X => r) observed
  constructor
  · intro h w
    obtain ⟨r, hr⟩ := hscore.mp h w
    obtain ⟨q, hq⟩ := ranking_to_path r
    rw [hq, dot_pathVector] at hr
    exact hr.trans (pathScore_le_potential deletionGraph _ _
      (bellman_isPotential deletionGraph _) q)
  · intro h
    apply hscore.mpr
    intro w
    let c : Edge X → ℝ := fun e => ∑ j, w j * FlowScores.incidence j e
    obtain ⟨q, hq⟩ := bellman_attained deletionGraph
      (fun S T => FiniteMixture.dot c (stepVector S T)) Finset.univ
    obtain ⟨r, hr⟩ := path_to_ranking q
    refine ⟨r, ?_⟩
    rw [hr, dot_pathVector, ← hq]
    exact h w

end MathEconLib.Choice.Stochastic.RankingPaths
