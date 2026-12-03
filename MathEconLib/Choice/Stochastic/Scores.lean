/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Menus
public import MathEconLib.Probability.FinDist.ObservableMixture

/-!
# Observable scores on any finite family of menus

Use one coordinate for each alternative in each observed menu. The dictionary
may contain any deterministic types, including the strict rankings.

## References and provenance

Menu-indexed adapter developed by Victor H. Aguiar for MathEconLib.
-/

@[expose] public section

set_option autoImplicit false

open MathEconLib.Probability
open MathEconLib.Probability.FiniteMixture

namespace MathEconLib.Choice.Stochastic.Scores

open Menus

variable {X I : Type*} {D : Set (Menu X)} [Fintype I]

abbrev Coordinate (D : Set (Menu X)) := (A : D) × ↥A.val.val

def vector (p : Rule D) (j : Coordinate D) : ℝ := (p j.1).pmf j.2

noncomputable def vertex (types : I → Deterministic X) (i : I) (j : Coordinate D) : ℝ := by
  classical
  exact (FinDist.pure (types i j.1.val)).pmf j.2

theorem commonMixture_iff_vector (types : I → Deterministic X) (p : Rule D) :
    IsCommonMixture types p ↔ IsMixture (vertex (D := D) types) (vector p) := by
  constructor
  · rintro ⟨weights, rfl⟩
    exact ⟨weights, fun _ => rfl⟩
  · rintro ⟨weights, h⟩
    refine ⟨weights, funext fun A => FinDist.ext _ _ fun x => ?_⟩
    exact h ⟨A, x⟩

/-- A score can depend on the menu as well as the chosen alternative. -/
theorem commonMixture_iff_scores [Fintype D] [Nonempty I]
    (types : I → Deterministic X) (p : Rule D) :
    IsCommonMixture types p ↔ ∀ w : Coordinate D → ℝ,
      dotProduct w (vector p) ≤ supportValue (vertex (D := D) types) w := by
  rw [commonMixture_iff_vector, isMixture_iff_forall_dot_le_supportValue]

end MathEconLib.Choice.Stochastic.Scores
