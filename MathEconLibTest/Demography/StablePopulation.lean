/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Stable population public-import pins

Compile-time checks of the public statements of `MathEconLib.Demography.StablePopulation`. Each pin
fixes a declaration's type, so an accidental change to a hypothesis or conclusion fails the build.
Only `MathEconLib` is imported, so a missing export fails these checks; the worked example is pinned
separately in `MathEconLibTest.Demography.StablePopulationExamples`.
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
