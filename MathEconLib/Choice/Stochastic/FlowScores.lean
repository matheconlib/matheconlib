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

export RandomUtility.Flow (observe_edges)

open scoped Classical in
/-- Every score on observed menu choices has an equivalent score on ranking
edges. The supplied type dictionary can impose restrictions across a whole path. -/
theorem commonMixture_iff_edgeScores (r : I → Ranking.Order X) (p : Rule D) :
    IsCommonMixture (fun i => Ranking.choose (r i)) p ↔
      ∀ w : Scores.Coordinate D → ℝ, ∃ i,
        dotProduct w (Scores.vector p) ≤
          dotProduct (fun e => ∑ j, w j * incidence j e) (edgeVertex (r i)) := by
  classical
  rw [Scores.commonMixture_iff_vector]
  have h : Scores.vertex (D := D) (fun i => Ranking.choose (r i)) =
      fun i => FiniteMixture.Affine.observe incidence 0 (edgeVertex (r i)) := by
    funext i j
    exact (observe_edges (r i) j).symm
  rw [h, FiniteMixture.Affine.isMixture_observe_iff_scores
    (fun i => edgeVertex (r i)) incidence 0 (Scores.vector p)]
  simp [Matrix.vecMul, dotProduct]

end MathEconLib.Choice.Stochastic.FlowScores
