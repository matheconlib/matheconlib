/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Choice.Stochastic.RankingScores

/-! A client can test ranking scores on a partial menu domain using the native ranking API. -/

assert_not_exists Falmagne.blockMarschak

open MathEconLib.Probability MathEconLib.Choice.Stochastic
open Menus

open scoped Classical in
example {X : Type*} [Fintype X] [DecidableEq X] (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ w : Scores.Coordinate D → ℝ,
        dotProduct w (Scores.vector p) ≤
          FiniteMixture.supportValue (Scores.vertex (D := D) Ranking.choose) w :=
  RandomUtility.partialMenu_iff_scores D p
