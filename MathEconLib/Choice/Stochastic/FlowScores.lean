/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.AffineObservation
public import MathEconLib.Choice.Stochastic.Flow
public import MathEconLib.Choice.Stochastic.Scores

/-!
# Observable scores for a finite dictionary of ranking paths

This module transports observable menu scores to subset-lattice edge scores.
The observation matrix sends a ranking's edge indicators to choices on the
observed menus. Transposing it converts menu rewards to edge rewards.

## References and provenance

Samuel Fiorini (2004), *A short proof of a theorem of Falmagne*,
Journal of Mathematical Psychology **48**(1), 80–82.
[DOI: 10.1016/j.jmp.2003.11.003](https://doi.org/10.1016/j.jmp.2003.11.003).

Ported from Victor H. Aguiar's Apache-2.0 development, module `MenuFlowScores`.
The subset-flow and ranking-edge identities reuse the attributed
`EconomicsNextProof` development of Arthur Freitas Ramos, David Barros Hulak,
and Ruy Jose Guerra Barretto de Queiroz.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Choice.Stochastic.FlowScores

open BigOperators MathEconLib.Probability
open Menus FiniteMixture RandomUtility.Flow

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {D : Set (Menu X)}

/-- Row for choosing one alternative on one observed menu. The edge `(x,S)`
deletes `x` from the remaining set `S`; only valid edges are coordinates. -/
def incidence (j : Scores.Coordinate D) (e : Edge X) : ℝ :=
  if e.1.1 = j.2.val ∧ j.1.val.val ⊆ e.1.2 then 1 else 0

open scoped Classical in
theorem observe_edges (r : Ranking.Order X) (j : Scores.Coordinate D) :
    FiniteMixture.Affine.observe incidence 0 (edgeVertex r) j =
      Scores.vertex Ranking.choose r j := by
  classical
  trans EconomicsNextProof.upperSum (Falmagne.rankingEdge r.val j.2.val) j.1.val.val
  · simp only [FiniteMixture.Affine.observe, Pi.zero_apply, zero_add]
    calc
      (∑ e : Edge X, incidence j e * edgeVertex r e) =
          ∑ e : X × Finset X,
            (if e.1 = j.2.val ∧ j.1.val.val ⊆ e.2 then 1 else 0) *
              Falmagne.rankingEdge r.val e.1 e.2 := by
        symm
        apply Finset.sum_congr_set {e : X × Finset X | e.1 ∈ e.2}
        · intro e he
          rfl
        · intro e he
          change e.1 ∉ e.2 at he
          rw [Falmagne.rankingEdge_eq_zero_of_not_mem he, mul_zero]
      _ = _ := by
        simp only [Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, EconomicsNextProof.upperSum, Finset.sum_filter]
  · rw [Falmagne.upperSum_rankingEdge r.property _ _ j.2.property]
    have h := Ranking.rankingChoice_choose r j.1.val j.2
    by_cases he : Ranking.choose r j.1.val = j.2
    · simpa only [Scores.vertex, MathEconLib.Probability.FinDist.pure_pmf, ite_eq_left he] using h
    · simpa only [Scores.vertex, MathEconLib.Probability.FinDist.pure_pmf, ite_eq_right he] using h

open scoped Classical in
/-- Every score on observed menu choices has an equivalent score on ranking
edges. The supplied type dictionary can impose restrictions across a whole path. -/
theorem commonMixture_iff_edgeScores (r : I → Ranking.Order X) (p : Rule D) :
    IsCommonMixture (fun i => Ranking.choose (r i)) p ↔
      ∀ w : Scores.Coordinate D → ℝ, ∃ i,
        dot w (Scores.vector p) ≤
          dot (fun e => ∑ j, w j * incidence j e) (edgeVertex (r i)) := by
  classical
  rw [Scores.commonMixture_iff_vector]
  have h : Scores.vertex (D := D) (fun i => Ranking.choose (r i)) =
      fun i => FiniteMixture.Affine.observe incidence 0 (edgeVertex (r i)) := by
    funext i j
    exact (observe_edges (r i) j).symm
  rw [h, FiniteMixture.Affine.isMixture_observe_iff_scores]
  simp [dot]

end MathEconLib.Choice.Stochastic.FlowScores
