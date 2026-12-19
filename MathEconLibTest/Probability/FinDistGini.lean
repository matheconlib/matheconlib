/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-!
# The Gini coefficient of a finite distribution: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the statements proposed
in #590: the ramp form of the bottom mass, its area, and the pairwise form of the Gini coefficient.
The unequal-weight example lives in `MathEconLibExamples/Probability/Lorenz.lean`.
-/

open MathEconLib.Probability

namespace MathEconLibTest.FinDistGini

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

example : d.gini f = 1 - 2 * ∫ p in (0 : ℝ)..1, d.lorenz f p := rfl

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    d.bottomMass f p = ∑ a, d a * f a *
      ((max (p - d.probEvent {b | f b < f a}) 0 - max (p - d.probEvent {b | f b ≤ f a}) 0) /
        d.probEvent {b | f b = f a}) :=
  d.bottomMass_eq_sum_ramp f hp

example : ∫ p in (0 : ℝ)..1, d.bottomMass f p = ∑ a, d a * f a *
    (1 - (d.probEvent {b | f b < f a} + d.probEvent {b | f b ≤ f a}) / 2) :=
  d.integral_bottomMass f

example (hμ : d.expect f ≠ 0) :
    d.gini f = (∑ a, ∑ b, d a * d b * |f a - f b|) / (2 * d.expect f) :=
  d.gini_eq_sum_abs f hμ

end MathEconLibTest.FinDistGini
