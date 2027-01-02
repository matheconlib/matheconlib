/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-!
# Stable population example pins

Compile-time checks of the worked example in `MathEconLibExamples.Demography.StablePopulation`, kept
separate from `MathEconLibTest.Demography.StablePopulation` so the public-import pins there import
only `MathEconLib`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Demography MathEconLib.Examples.Demography.StablePopulation

example {lam : ℝ} (hlam : 0 < lam) (h : lotkaSum 3 fertGrowing surv lam⁻¹ = 1) : lam = 2 :=
  eq_two_of_lotkaSum_growing hlam h

example : netReproduction 3 fertGrowing surv = 6 := netReproduction_growing

example : IsBalancedGrowth 3 fertGrowing surv 2 (stableAgeVector surv 2) :=
  isBalancedGrowth_growing

example : ageRatio {2} {1} (survivorship surv) 2 < ageRatio {2} {1} (survivorship surv) 1 :=
  ageRatio_growing_lt_stationary

example : replacementRate (1 / 10) (ageRatio {2} {1} (survivorship surv) 2) = 2 / 5 :=
  replacementRate_growing
