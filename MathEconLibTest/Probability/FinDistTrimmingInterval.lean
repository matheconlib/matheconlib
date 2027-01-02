/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-! # Tests for the totals attainable by a subpopulation of given mass -/

set_option linter.privateModule false

open MathEconLib.Probability

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

example (p : ℝ) : Convex ℝ (d.partialWeights p) := d.convex_partialWeights p

example {p : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights p) :
    (fun a ↦ d.pmf a - w a) ∈ d.partialWeights (1 - p) := d.sub_mem_partialWeights hw

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (fun w ↦ ∑ a, w a * f a) '' d.partialWeights p =
      Set.Icc (d.bottomMass f p) (d.expect f - d.bottomMass f (1 - p)) :=
  d.image_partialWeights f hp

/-- The whole population carries the mean and nothing else. -/
example : (fun w ↦ ∑ a, w a * f a) '' d.partialWeights 1 = {d.expect f} := by
  rw [d.image_partialWeights f ⟨zero_le_one, le_rfl⟩, sub_self, d.bottomMass_one,
    d.bottomMass_zero, sub_zero, Set.Icc_self]

/-- An empty subpopulation carries nothing. -/
example : (fun w ↦ ∑ a, w a * f a) '' d.partialWeights 0 = {0} := by
  rw [d.image_partialWeights f ⟨le_rfl, zero_le_one⟩, sub_zero, d.bottomMass_one,
    d.bottomMass_zero, sub_self, Set.Icc_self]
