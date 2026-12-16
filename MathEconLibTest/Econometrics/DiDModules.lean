/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.StaggeredDiD.Draw

/-!
# Finite DiD without repeated sampling

The treatment and control draws can be coupled in different ways. If two designs
have the specified arm marginals, their mean scores agree even when the identifying
assumptions fail. They can have different variances.
-/

set_option linter.privateModule false

assert_not_exists ProbabilityTheory.HasSubgaussianMGF
assert_not_exists MathEconLib.Examples.Econometrics.StaggeredDiD.EventStudy

open MathEconLib.Examples.Econometrics.StaggeredDiD

-- The covariate space need not be finite to compare the two expected scores.
example {Ω K X Ξ Ξ' : Type*} [Fintype Ω] [Fintype K] [Fintype Ξ] [Fintype Ξ']
    {D : Panel Ω} {S : Study D K X} (P : S.Draw Ξ) (Q : S.Draw Ξ') (r ρ : K → X → ℝ) :
    P.law.expect (Weighted.score S.weights (P.contribution r ρ)) =
      Q.law.expect (Weighted.score S.weights (Q.contribution r ρ)) :=
  (P.expect_score r ρ).trans (Q.expect_score r ρ).symm
