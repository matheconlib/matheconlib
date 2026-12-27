/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Choice.Stochastic.RankingPaths

/-! The public ranking-path import exposes the Bellman test for observed menu choices. -/

open MathEconLib.Probability MathEconLib.Choice.Stochastic
open Menus PathScores

open scoped Classical in
example {X : Type*} [Fintype X] [DecidableEq X] {D : Set (Menu X)} (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ w : Scores.Coordinate D → ℝ,
        dotProduct w (Scores.vector p) ≤
          bellman RankingPaths.deletionGraph
            (fun S T ↦ dotProduct (fun e ↦ ∑ j, w j * RandomUtility.Flow.incidence j e)
              (RankingPaths.stepVector S T)) Finset.univ :=
  RankingPaths.commonMixture_iff_bellman p
