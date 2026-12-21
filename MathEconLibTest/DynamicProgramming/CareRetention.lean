/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # Job retention and backup care through the examples umbrella -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.DynamicProgramming.StochasticBellman.CareRetention NNReal

noncomputable section

private def primary : unitInterval := ⟨1 / 10, by norm_num [Set.mem_Icc]⟩
private def covered : unitInterval := ⟨1 / 100, by norm_num [Set.mem_Icc]⟩
private def separation : unitInterval := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
private def rehiring : unitInterval := ⟨1 / 20, by norm_num [Set.mem_Icc]⟩

example : price primary covered separation rehiring 210 200 (9 / 10) = 117 / 2 := by
  norm_num [price, primary, covered, separation, rehiring]

example : price primary covered 0 rehiring 210 200 (9 / 10) = 18 := by
  norm_num [price, primary, covered, rehiring]

example (f : ℝ) :
    let M := model primary covered separation rehiring 210 200 f
    let v := valueFunction M (9 / 10) (by norm_num)
    (score M (9 / 10) v true true = v true ↔ f ≤ 117 / 2) ∧
    (score M (9 / 10) v true false = v true ↔ 117 / 2 ≤ f) := by
  have e : price primary covered separation rehiring 210 200 (9 / 10) = 117 / 2 := by
    norm_num [price, primary, covered, separation, rehiring]
  intro M v
  rw [← e]
  exact buy_attains_iff primary covered separation rehiring 210 200 f (9 / 10) (by norm_num)
