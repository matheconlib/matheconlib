/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.Affiliation.FinDist

/-! # Posterior order on a finite signal grid

For uniform signals on a three-by-three grid, moving from the box `[0,1]²` to the overlapping
box `[1,2]²` yields a stochastically higher conditional distribution.
-/

@[expose] public section

open Finset MeasureTheory MathEconLib.Probability

namespace MathEconLib.Auction.Affiliation.PosteriorBoxExamples

/-- The two signals each have three ordered levels. -/
abbrev Grid := Fin 3 × Fin 3

/-- The box with both signals at most one. -/
def lowerBox : Set Grid := Set.Icc (0, 0) (1, 1)

/-- The box with both signals at least one. -/
def upperBox : Set Grid := Set.Icc (1, 1) (2, 2)

noncomputable local instance : DecidablePred (· ∈ lowerBox) := Classical.decPred _
noncomputable local instance : DecidablePred (· ∈ upperBox) := Classical.decPred _

/-- Every nonempty event on the grid has positive probability under the uniform law. -/
theorem uniform_probEvent_pos (E : Set Grid) [DecidablePred (· ∈ E)] (hE : E.Nonempty) :
    0 < (FinDist.uniform : FinDist Grid).probEvent E := by
  obtain ⟨x, hx⟩ := hE
  rw [FinDist.probEvent_eq_sum_filter]
  refine Finset.sum_pos (fun y _ ↦ ?_) ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  norm_num [FinDist.uniform_apply, Fintype.card_prod]

/-- The uniform posterior conditional on both signals being at most one. -/
noncomputable def lowerPosterior : FinDist Grid :=
  FinDist.uniform.conditionalOn lowerBox
    (uniform_probEvent_pos lowerBox ⟨(1, 1), (show (0, 0) ≤ ((1, 1) : Grid) by decide), le_rfl⟩)

/-- The uniform posterior conditional on both signals being at least one. -/
noncomputable def upperPosterior : FinDist Grid :=
  FinDist.uniform.conditionalOn upperBox
    (uniform_probEvent_pos upperBox ⟨(1, 1), le_rfl, (show (1, 1) ≤ ((2, 2) : Grid) by decide)⟩)

/-- The posterior on the higher box has greater expectation for every increasing payoff. -/
theorem stochasticLE_uniform_box_posteriors :
    StochasticLE lowerPosterior.toMeasure upperPosterior.toMeasure := by
  unfold lowerPosterior upperPosterior
  apply stochasticLE_conditionalOn_of_strongSetLE
  · exact strongSetLE_Icc (show (0, 0) ≤ ((1, 1) : Grid) by decide)
      (show (1, 1) ≤ ((2, 2) : Grid) by decide)
  · intro _ _ _ _
    simp only [FinDist.uniform_apply, le_rfl]

end MathEconLib.Auction.Affiliation.PosteriorBoxExamples
