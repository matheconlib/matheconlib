/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-!
# Pay-as-you-go example public-import pins

Compile-time checks of the public statements of
`MathEconLibExamples.Macroeconomics.PayAsYouGo`. Each pin fixes a declaration's type, so an
accidental change to a hypothesis or conclusion fails the build.
-/

set_option linter.privateModule false

open MathEconLib.Examples.Macroeconomics.PayAsYouGo Finset Filter Topology

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    0 < paygGain τ G Γ R w ↔ R < G * Γ :=
  paygGain_pos_iff hτ hw hR

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    paygGain τ G Γ R w = 0 ↔ G * Γ = R :=
  paygGain_eq_zero_iff hτ hw hR

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    paygGain τ G Γ R w < 0 ↔ G * Γ < R :=
  paygGain_neg_iff hτ hw hR

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    lifetimeWealthFunded τ R w < lifetimeWealthPayg τ G Γ R w ↔ R < G * Γ :=
  lifetimeWealthFunded_lt_payg_iff hτ hw hR

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    budgetSet R w ⊆ budgetSet R (lifetimeWealthPayg τ G Γ R w) ↔ R ≤ G * Γ :=
  budgetSet_subset_payg_iff hτ hw hR

example {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    budgetSet R w ⊂ budgetSet R (lifetimeWealthPayg τ G Γ R w) ↔ R < G * Γ :=
  budgetSet_ssubset_payg_iff hτ hw hR

example (τ C₀ g : ℝ) {R : ℝ} (hR : R ≠ 0) (T : ℕ) :
    τ * C₀ + ∑ t ∈ range T, cohortGain τ C₀ g R t = τ * C₀ * (g / R) ^ T :=
  presentValue_gains τ C₀ g hR T

example (τ C₀ : ℝ) {g R : ℝ} (hR : 0 < R) (hg : 0 ≤ g) (hgR : g < R) :
    Tendsto (fun T => ∑ t ∈ range T, cohortGain τ C₀ g R t) atTop (𝓝 (-(τ * C₀))) :=
  tendsto_sum_cohortGain τ C₀ hR hg hgR

example : paygGain (1 / 10) (99 / 100) (101 / 100) (21 / 20) 100 = -(501 / 1050) :=
  paygGain_shrinking
