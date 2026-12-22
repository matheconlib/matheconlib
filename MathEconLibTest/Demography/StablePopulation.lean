/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import MathEconLibExamples

/-!
# Stable population public-import pins

Compile-time checks of the public statements of `MathEconLib.Demography.StablePopulation` and its
worked example. Each pin fixes a declaration's type, so an accidental change to a hypothesis or
conclusion fails the build. Only the public umbrellas are imported, so a missing export fails these
checks.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Demography Finset

example {n : ℕ} {F s N : ℕ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (h : IsBalancedGrowth n F s lam N) : ∀ a < n, N a = N 0 * stableAgeVector s lam a :=
  eq_mul_stableAgeVector_of_isBalancedGrowth hlam h

example {n : ℕ} (hn : 0 < n) (F s : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsBalancedGrowth n F s lam (stableAgeVector s lam) ↔ lotkaSum n F s lam⁻¹ = 1 :=
  isBalancedGrowth_stableAgeVector_iff hn F s hlam

example {n : ℕ} {F s : ℕ → ℝ} (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) :
    ∃! lam : ℝ, 0 < lam ∧ lotkaSum n F s lam⁻¹ = 1 :=
  existsUnique_lotkaSum_inv_eq_one hnn hpos

example {n : ℕ} {F s : ℕ → ℝ} (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) : 1 < lam ↔ 1 < netReproduction n F s :=
  one_lt_iff_one_lt_netReproduction hnn hpos hlam hroot

example {n : ℕ} {F s : ℕ → ℝ} (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) : lam = 1 ↔ netReproduction n F s = 1 :=
  eq_one_iff_netReproduction_eq_one hnn hpos hlam hroot

example {n : ℕ} {F s : ℕ → ℝ} (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) : lam < 1 ↔ netReproduction n F s < 1 :=
  lt_one_iff_netReproduction_lt_one hnn hpos hlam hroot

example {O W : Finset ℕ} {w : ℕ → ℝ} (hO : O.Nonempty) (hW : W.Nonempty)
    (hwO : ∀ a ∈ O, 0 < w a) (hwW : ∀ b ∈ W, 0 < w b) (hOW : ∀ a ∈ O, ∀ b ∈ W, b < a) :
    StrictAntiOn (ageRatio O W w) (Set.Ioi 0) :=
  ageRatio_strictAntiOn hO hW hwO hwW hOW

example {O W : Finset ℕ} {w : ℕ → ℝ} (hO : O.Nonempty) (hW : W.Nonempty)
    (hwO : ∀ a ∈ O, 0 < w a) (hwW : ∀ b ∈ W, 0 < w b) (hOW : ∀ a ∈ O, ∀ b ∈ W, b < a)
    {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun lam => replacementRate τ (ageRatio O W w lam)) (Set.Ioi 0) :=
  replacementRate_strictMonoOn hO hW hwO hwW hOW hτ

section Example

open MathEconLib.Examples.Demography.StablePopulation

example {lam : ℝ} (hlam : 0 < lam) (h : lotkaSum 3 fertGrowing surv lam⁻¹ = 1) : lam = 2 :=
  eq_two_of_lotkaSum_growing hlam h

example : netReproduction 3 fertGrowing surv = 6 := netReproduction_growing

example : IsBalancedGrowth 3 fertGrowing surv 2 (stableAgeVector surv 2) :=
  isBalancedGrowth_growing

example : ageRatio {2} {1} (survivorship surv) 2 < ageRatio {2} {1} (survivorship surv) 1 :=
  ageRatio_growing_lt_stationary

example : replacementRate (1 / 10) (ageRatio {2} {1} (survivorship surv) 2) = 2 / 5 :=
  replacementRate_growing

end Example
