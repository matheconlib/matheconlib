/-
Copyright (c) 2026 Victor Xiao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor Xiao
-/
module

import MathEconLib

/-!
# Equality of expectations from agreement on the support

The payoff space needs no order. Values at zero-mass outcomes may differ.
-/

open MathEconLib.Probability

example {α V : Type*} [Fintype α] [AddCommMonoid V] [Module ℝ V]
    (d : FinDist α) {f g : α → V} (h : ∀ a ∈ d.support, f a = g a) :
    d.expect f = d.expect g :=
  d.expect_congr_of_support h

example :
    let f : Bool → ℝ × ℝ := fun b ↦ if b then (1, 0) else (0, 1)
    let g : Bool → ℝ × ℝ := fun _ ↦ (0, 1)
    (FinDist.pure false).expect f = (FinDist.pure false).expect g ∧ f true ≠ g true := by
  intro f g
  refine ⟨(FinDist.pure false).expect_congr_of_support ?_, by simp [f, g]⟩
  simp [FinDist.support_pure, f, g]
