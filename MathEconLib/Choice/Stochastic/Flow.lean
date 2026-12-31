/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.RandomUtility
public import MathEconLib.Probability.FinDist.AffineObservation

/-!
# Subset-lattice flow characterization of ranking mixtures

An edge `(x,A)` with `x ∈ A` runs from `A` to `A.erase x`. The full set
is the unit source, the empty set the unit sink, and all other vertices conserve
flow. Observed choice probabilities are sums of edge weights over supersets.
The constructive converse reuses the finite path decomposition proved in the
attributed `EconomicsNextProof.Flow` development.

## References and provenance

Samuel Fiorini (2004), *A short proof of a theorem of Falmagne*,
Journal of Mathematical Psychology **48**(1), 80–82.
[DOI: 10.1016/j.jmp.2003.11.003](https://doi.org/10.1016/j.jmp.2003.11.003).

Ported from Victor H. Aguiar's Apache-2.0 development, module `RankingFlow`.
The subset-flow and ranking-edge identities reuse the attributed
`EconomicsNextProof` development of Arthur Freitas Ramos, David Barros Hulak,
and Ruy Jose Guerra Barretto de Queiroz.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Choice.Stochastic.RandomUtility.Flow

open BigOperators MathEconLib.Probability

open Menus FullMenus EconomicsNextProof

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- The finite coordinate type contains actual edges only. -/
abbrev Edge (X : Type*) := {e : X × Finset X // e.1 ∈ e.2}

/-- Restriction to valid edges; no condition on off-edge values is introduced. -/
def edgeVector (q : X → Finset X → ℝ) : Edge X → ℝ := fun e => q e.1.1 e.1.2

/-- Row for choosing one alternative on one observed menu. The edge `(x,S)`
deletes `x` from the remaining set `S`; only valid edges are coordinates. -/
def incidence {D : Set (Menu X)} (j : Scores.Coordinate D) (e : Edge X) : ℝ :=
  if e.1.1 = j.2.val ∧ j.1.val.val ⊆ e.1.2 then 1 else 0

omit [Nonempty X] in
/-- Observing a valid-edge vector sums the flow on all supersets of the menu. -/
lemma observe_edgeVector {D : Set (Menu X)} (q : X → Finset X → ℝ)
    (j : Scores.Coordinate D) :
    FiniteMixture.Affine.observe incidence 0 (edgeVector q) j =
      upperSum (q j.2.val) j.1.val.val := by
  classical
  change (0 : ℝ) + (∑ e : Edge X, incidence j e * edgeVector q e) = _
  rw [zero_add]
  calc
    _ = ∑ e : X × Finset X,
        (if e.1 = j.2.val ∧ j.1.val.val ⊆ e.2 then 1 else 0) * q e.1 e.2 := by
      symm
      apply Finset.sum_congr_set {e : X × Finset X | e.1 ∈ e.2}
      · intro e he
        rfl
      · intro e he
        have h : ¬ (e.1 = j.2.val ∧ j.1.val.val ⊆ e.2) := by
          rintro ⟨hx, hs⟩
          apply he
          change e.1 ∈ e.2
          rw [hx]
          exact hs j.2.property
        simp [h]
    _ = _ := by
      simp only [Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, upperSum, Finset.sum_filter]

/-- The sink receives the full unit mass at the empty set. -/
def SinkBalance (q : X → Finset X → ℝ) : Prop := (∑ x : X, q x {x}) = 1

/-- Only `x ∈ A` coordinates are edges; other coordinates are unused. Both
boundary balances are explicit. The sink equation is redundant but informative. -/
structure IsUnitFlow (q : X → Finset X → ℝ) : Prop where
  nonneg : ∀ x A, x ∈ A → 0 ≤ q x A
  source : (∑ x : X, q x Finset.univ) = 1
  conserve : ∀ A : Finset X, A.Nonempty → A ≠ Finset.univ →
    (∑ x ∈ A, q x A) = ∑ x ∈ Finset.univ \ A, q x (insert x A)
  sink : SinkBalance q

/-- The projection is imposed only at genuinely observed menu coordinates. -/
def Recovers {D : Set (Menu X)} (q : X → Finset X → ℝ) (p : Rule D) : Prop :=
  Scores.vector p = FiniteMixture.Affine.observe incidence 0 (edgeVector q)

omit [Nonempty X] in
/-- Recovery uses the same incidence matrix that transports menu scores. -/
lemma recovers_iff_observe {D : Set (Menu X)} (q : X → Finset X → ℝ) (p : Rule D) :
    Recovers q p ↔ Scores.vector p =
      FiniteMixture.Affine.observe incidence 0 (edgeVector q) := Iff.rfl

omit [Nonempty X] in
/-- Coordinate form of incidence recovery. -/
lemma recovers_iff_upperSum {D : Set (Menu X)} (q : X → Finset X → ℝ) (p : Rule D) :
    Recovers q p ↔ ∀ (A : D) (x : ↥A.1.1), (p A).pmf x = upperSum (q x) A.1.1 := by
  unfold Recovers
  constructor
  · intro h A x
    exact (congrFun h ⟨A, x⟩).trans (observe_edgeVector q ⟨A, x⟩)
  · intro h
    funext j
    exact (h j.1 j.2).trans (observe_edgeVector q j).symm

omit [Nonempty X] in
/-- A rule recovered from nonnegative edges satisfies regularity on nested observed menus. -/
theorem Recovers.regularity {D : Set (Menu X)} {q : X → Finset X → ℝ} {p : Rule D}
    (hp : Recovers q p) (hq : ∀ x S, x ∈ S → 0 ≤ q x S) {A B : D}
    (hAB : A.val.val ⊆ B.val.val) (x : ↥A.val.val) :
    (p B).pmf ⟨x, hAB x.property⟩ ≤ (p A).pmf x := by
  have h := (recovers_iff_upperSum q p).mp hp
  rw [h B ⟨x, hAB x.property⟩, h A x]
  unfold upperSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ ?_) ?_
  · exact fun S _ hBS ↦ hAB.trans hBS
  · exact fun S hS _ ↦ hq x S ((Finset.mem_filter.mp hS).2 x.property)

omit [Nonempty X] in
lemma IsUnitFlow.toIsFlow {q : X → Finset X → ℝ} (hq : IsUnitFlow q) :
    Falmagne.IsFlow q 1 := ⟨hq.nonneg, hq.source, hq.conserve⟩

/-- Decomposition returns an actual normalized law on complete strict rankings,
with its edge marginals equal to the supplied feasible flow. -/
theorem exists_rankingLaw {q : X → Finset X → ℝ} (hq : Falmagne.IsFlow q 1) :
    ∃ w : Falmagne.RankingLaw X, Falmagne.IsRankingLaw w ∧
      ∀ x A, x ∈ A → Falmagne.lawFlow w x A = q x A := by
  obtain ⟨w, hn, hr, hm, he⟩ := Falmagne.flow_decomposition hq
  refine ⟨w, ⟨hn, hr, hm⟩, ?_⟩
  intro x A hx
  calc
    Falmagne.lawFlow w x A = w.sum (fun l a => a * Falmagne.pathFlow l x A) := by
      unfold Falmagne.lawFlow Finsupp.sum
      apply Finset.sum_congr rfl
      intro l hl
      change w l * Falmagne.rankingEdge l x A = w l * Falmagne.pathFlow l x A
      rw [Falmagne.pathFlow_eq_rankingEdge (hr l hl)]
    _ = q x A := he x A hx

omit [Nonempty X] in
/-- Each edge contributes once to total outflow and once to total inflow. -/
lemma sum_outflow_eq_sum_inflow (q : X → Finset X → ℝ) :
    (∑ A, Falmagne.outflow q A) = ∑ A, Falmagne.inflow q A := by
  classical
  have reindex (x : X) :
      (∑ A ∈ Finset.univ.filter (fun A : Finset X => x ∈ A), q x A) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset X => x ∉ A), q x (insert x A) := by
    refine Finset.sum_bij' (fun A _ => A.erase x) (fun A _ => insert x A) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro A hA
      exact Finset.insert_erase (Finset.mem_filter.mp hA).2
    · intro A hA
      exact Finset.erase_insert (Finset.mem_filter.mp hA).2
    · intro A hA
      rw [Finset.insert_erase (Finset.mem_filter.mp hA).2]
  calc
    _ = ∑ A : Finset X, ∑ x : X, if x ∈ A then q x A else 0 := by
      simp [Falmagne.outflow]
    _ = ∑ x : X, ∑ A : Finset X, if x ∉ A then q x (insert x A) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by simpa only [Finset.sum_filter] using reindex x
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Falmagne.inflow, Finset.sdiff_eq_filter, Finset.sum_filter]

/-- Interior conservation and source normalization imply sink balance for signed flows. -/
theorem sink_of_source_conserve {q : X → Finset X → ℝ}
    (source : (∑ x, q x Finset.univ) = 1)
    (conserve : ∀ A : Finset X, A.Nonempty → A ≠ Finset.univ →
      Falmagne.outflow q A = Falmagne.inflow q A) : SinkBalance q := by
  classical
  have div (A : Finset X) : Falmagne.outflow q A - Falmagne.inflow q A =
      (if A = Finset.univ then (1 : ℝ) else 0) -
      (if A = ∅ then ∑ x, q x {x} else 0) := by
    by_cases he : A = ∅
    · subst A
      simp [Falmagne.outflow, Falmagne.inflow, Finset.univ_nonempty.ne_empty.symm]
    by_cases hu : A = Finset.univ
    · subst A
      simp [Falmagne.outflow, Falmagne.inflow, source, he]
    · simp [he, hu, conserve A (Finset.nonempty_iff_ne_empty.mpr he) hu]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun A _ => div A)
  simp only [Finset.sum_sub_distrib, sum_outflow_eq_sum_inflow, sub_self,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The sink balance for a nonnegative unit flow follows from its linear equations. -/
theorem sink_of_isFlow {q : X → Finset X → ℝ} (hq : Falmagne.IsFlow q 1) :
    SinkBalance q := sink_of_source_conserve hq.source hq.conserve

lemma isUnitFlow_iff (q : X → Finset X → ℝ) :
    IsUnitFlow q ↔ Falmagne.IsFlow q 1 := by
  exact ⟨IsUnitFlow.toIsFlow, fun h => ⟨h.nonneg, h.source, h.conserve, sink_of_isFlow h⟩⟩

/-- The valid-edge incidence vector of a complete ranking path. -/
noncomputable def edgeVertex (r : Ranking.Order X) : Edge X → ℝ :=
  fun e => Falmagne.rankingEdge r.1 e.1.1 e.1.2

open scoped Classical in
omit [Nonempty X] in
/-- Incidence sends a ranking path to its deterministic menu choices. -/
theorem observe_edges {D : Set (Menu X)} (r : Ranking.Order X) (j : Scores.Coordinate D) :
    FiniteMixture.Affine.observe incidence 0 (edgeVertex r) j =
      Scores.vertex Ranking.choose r j := by
  classical
  trans EconomicsNextProof.upperSum (Falmagne.rankingEdge r.val j.2.val) j.1.val.val
  · exact observe_edgeVector (Falmagne.rankingEdge r.val) j
  · rw [Falmagne.upperSum_rankingEdge r.property _ _ j.2.property]
    have h := Ranking.rankingChoice_choose r j.1.val j.2
    by_cases he : Ranking.choose r j.1.val = j.2
    · simpa only [Scores.vertex, MathEconLib.Probability.FinDist.pure_pmf, ite_eq_left he] using h
    · simpa only [Scores.vertex, MathEconLib.Probability.FinDist.pure_pmf, ite_eq_right he] using h

/-- The unit flow polytope is exactly the convex hull of strict-ranking paths,
with equality imposed only on actual lattice edges. -/
theorem isUnitFlow_iff_edgeMixture (q : X → Finset X → ℝ) :
    IsUnitFlow q ↔ FiniteMixture.IsMixture edgeVertex (edgeVector q) := by
  classical
  constructor
  · intro hq
    obtain ⟨w, hw, he⟩ := exists_rankingLaw hq.toIsFlow
    refine ⟨Ranking.ofLaw w hw, ?_⟩
    intro e
    change q e.1.1 e.1.2 = ∑ r : Ranking.Order X,
      w r.1 * Falmagne.rankingEdge r.1 e.1.1 e.1.2
    rw [← Ranking.law_sum w hw (fun l => Falmagne.rankingEdge l e.1.1 e.1.2)]
    exact (he e.1.1 e.1.2 e.2).symm
  · rintro ⟨d, hd⟩
    have he (x : X) (A : Finset X) (hx : x ∈ A) :
        q x A = ∑ r : Ranking.Order X, d.pmf r * Falmagne.pathFlow r.1 x A := by
      have h := hd ⟨(x, A), hx⟩
      change q x A = ∑ r, d.pmf r * Falmagne.rankingEdge r.1 x A at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro r _
      rw [Falmagne.pathFlow_eq_rankingEdge r.property]
    have hout (A : Finset X) : Falmagne.outflow q A =
        ∑ r : Ranking.Order X, d.pmf r * Falmagne.outflow (Falmagne.pathFlow r.1) A := by
      unfold Falmagne.outflow
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      exact he x A hx
    have hin (A : Finset X) : Falmagne.inflow q A =
        ∑ r : Ranking.Order X, d.pmf r * Falmagne.inflow (Falmagne.pathFlow r.1) A := by
      unfold Falmagne.inflow
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact he x (insert x A) (Finset.mem_insert_self _ _)
    apply (isUnitFlow_iff q).mpr
    constructor
    · intro x A hx
      rw [he x A hx]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (d.nonneg r) (Falmagne.pathFlow_nonneg _ _ _)
    · rw [hout]
      calc
        _ = ∑ r : Ranking.Order X, d.pmf r := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Falmagne.pathFlow_source _ r.2.1 r.2.2, mul_one]
        _ = 1 := d.sum_one
    · intro A hA hproper
      rw [hout, hin]
      apply Finset.sum_congr rfl
      intro r _
      rw [Falmagne.pathFlow_conserve _ r.2.1 r.2.2 A hA hproper]

/-- Extend an actual edge vector to the coordinate convention of the flow theorem. -/
def extendEdges (z : Edge X → ℝ) (x : X) (A : Finset X) : ℝ :=
  if h : x ∈ A then z ⟨(x, A), h⟩ else 0

omit [Fintype X] [Nonempty X] in
@[simp] lemma edgeVector_extendEdges (z : Edge X → ℝ) : edgeVector (extendEdges z) = z := by
  funext e
  simp [edgeVector, extendEdges, e.2]

/-- Feasibility on actual lattice edges. -/
def IsEdgeUnitFlow (z : Edge X → ℝ) : Prop := IsUnitFlow (extendEdges z)

theorem isEdgeUnitFlow_iff (q : X → Finset X → ℝ) :
    IsEdgeUnitFlow (edgeVector q) ↔ IsUnitFlow q := by
  simp only [IsEdgeUnitFlow, isUnitFlow_iff_edgeMixture, edgeVector_extendEdges]

/-- Arbitrary affine measurements of valid edge flows have an exact ranking
mixture interpretation. This also covers observing selected options only. -/
theorem affine_edgeMixture_iff_flow {K : Type*}
    (A : K → Edge X → ℝ) (b y : K → ℝ) :
    FiniteMixture.IsMixture (fun r => FiniteMixture.Affine.observe A b (edgeVertex r)) y ↔
      ∃ q : X → Finset X → ℝ, IsUnitFlow q ∧
        y = FiniteMixture.Affine.observe A b (edgeVector q) := by
  classical
  rw [FiniteMixture.Affine.isMixture_observe_iff edgeVertex A b y]
  constructor
  · rintro ⟨z, hz, hy⟩
    let q := extendEdges z
    have he : edgeVector q = z := edgeVector_extendEdges z
    refine ⟨q, (isUnitFlow_iff_edgeMixture q).mpr ?_, ?_⟩
    · rwa [he]
    · rwa [he]
  · rintro ⟨q, hq, hy⟩
    exact ⟨edgeVector q, (isUnitFlow_iff_edgeMixture q).mp hq, hy⟩

/-- On an arbitrary observed menu domain, one flow on the full subset lattice
must match just the observed coordinates. No completion probabilities occur in
the feasibility statement. -/
theorem partialMenu_iff_flow (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∃ q : X → Finset X → ℝ, IsUnitFlow q ∧ Recovers q p := by
  classical
  rw [Scores.commonMixture_iff_vector]
  have h : Scores.vertex (D := D) Ranking.choose =
      fun r => FiniteMixture.Affine.observe incidence 0 (edgeVertex r) :=
    funext fun r => funext fun j => (observe_edges r j).symm
  rw [h]
  exact affine_edgeMixture_iff_flow incidence 0 (Scores.vector p)

omit [Nonempty X] in
/-- In a common ranking mixture, expanding an observed menu weakly reduces
the choice probability of every alternative in the smaller menu. -/
theorem regularity_of_commonMixture {D : Set (Menu X)} {p : Rule D}
    (hp : IsCommonMixture (Ranking.choose (X := X)) p) {A B : D}
    (hAB : A.val.val ⊆ B.val.val) (x : ↥A.val.val) :
    (p B).pmf ⟨x, hAB x.property⟩ ≤ (p A).pmf x := by
  let hX : Nonempty X := ⟨x.val⟩
  obtain ⟨q, hq, hrecovers⟩ := (partialMenu_iff_flow D p).mp hp
  exact hrecovers.regularity hq.nonneg hAB x

/-- Full-menu random utility is equivalent to a feasible nonnegative unit flow
whose superset sums reproduce every choice probability. -/
theorem fullMenu_iff_flow (p : FullRule X) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∃ q : X → Finset X → ℝ, IsUnitFlow q ∧ Recovers q p :=
  partialMenu_iff_flow Set.univ p

/-- A recovered observed rule is generated by the ranking law decomposed from
its flow; no values for unobserved probabilities are assumed. -/
theorem commonMixture_of_flow {D : Set (Menu X)} (p : Rule D)
    {q : X → Finset X → ℝ} (hq : IsUnitFlow q) (hp : Recovers q p) :
    IsCommonMixture (Ranking.choose (X := X)) p :=
  (partialMenu_iff_flow D p).mpr ⟨q, hq, hp⟩

/-- On any observed domain, a feasible vector on actual edges projects to the data. -/
theorem partialMenu_iff_edgeFlow (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∃ z : Edge X → ℝ, IsEdgeUnitFlow z ∧
        Scores.vector p = FiniteMixture.Affine.observe incidence 0 z := by
  rw [partialMenu_iff_flow]
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨edgeVector q, (isEdgeUnitFlow_iff q).mpr hq, (recovers_iff_observe q p).mp hp⟩
  · rintro ⟨z, hz, hp⟩
    exact ⟨extendEdges z, hz, (recovers_iff_observe _ p).mpr (by simpa using hp)⟩

end MathEconLib.Choice.Stochastic.RandomUtility.Flow
