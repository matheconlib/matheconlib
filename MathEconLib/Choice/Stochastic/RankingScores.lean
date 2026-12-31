/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Rankings
public import MathEconLib.Choice.Stochastic.Scores

/-!
# Observable score inequalities for strict ranking mixtures

A score compares a menu-indexed rule with deterministic strict rankings.
-/

@[expose] public section

set_option autoImplicit false

open MathEconLib.Probability

namespace MathEconLib.Choice.Stochastic.RandomUtility

open Menus

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical in
/-- A directly observable alternative to solving for the unobserved menus:
in any scoring system, the expected data score cannot beat every strict ranking. -/
theorem partialMenu_iff_scores (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ w : Scores.Coordinate D → ℝ,
        dotProduct w (Scores.vector p) ≤
          FiniteMixture.supportValue (Scores.vertex (D := D) Ranking.choose) w :=
  Scores.commonMixture_iff_scores _ p

end MathEconLib.Choice.Stochastic.RandomUtility
