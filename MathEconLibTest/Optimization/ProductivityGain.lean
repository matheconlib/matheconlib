/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Optimization.ProductivityGain

/-!
# A larger productivity gain can justify a higher fee

Split a unit of capacity between outputs 2x and 1 − x. Both targets are one.
At the minimum gain of one half, x must be one third. Doubling productivity
allows x to fall to one quarter. With cost 9x, gross benefit 20 and outside
payoff 5, the two fee ceilings are 12 and 51/4.
-/

open MathEconLib.Probability MathEconLib.Optimization.ProductivityGain

namespace MathEconLibTest.ProductivityGain

private def output (i : Bool) (x : ℝ) := if i then 2 * x else 1 - x

private noncomputable def weights : FinDist Bool :=
  ⟨fun i ↦ if i then 1 / 3 else 2 / 3, by
    constructor
    · intro i
      cases i <;> norm_num
    · norm_num [Fintype.sum_bool]⟩

private theorem coverage :
    Coverage (Set.Icc 0 1) output (fun _ ↦ 1) (1 / 3) weights (2 / 3) := by
  constructor
  · norm_num
  · intro i
    cases i <;> norm_num [output]
  · intro y _
    norm_num [FinDist.expect_eq_sum, FinDist.pmf, weights, Fintype.sum_bool, output]
    linarith

example {r : ℝ} (hr : 0 ≤ r) :
    (∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ i, 1 ≤ (1 + r) * output i x) ↔ 1 / 2 ≤ r := by
  rw [threshold coverage (by intro; norm_num) hr]
  norm_num

private def affordable (r fee : ℝ) : Prop :=
  ∃ x ∈ Set.Icc (0 : ℝ) 1, (∀ i, 1 ≤ (1 + r) * output i x) ∧ 5 ≤ 20 - 9 * x - fee

example (fee : ℝ) : affordable (1 / 2) fee ↔ fee ≤ 12 := by
  constructor
  · rintro ⟨x, _, h, hb⟩
    have hu := h true
    norm_num [output] at hu
    linarith
  · intro h
    refine ⟨1 / 3, by norm_num, ?_, by linarith⟩
    intro i
    cases i <;> norm_num [output]

example (fee : ℝ) : affordable 1 fee ↔ fee ≤ 51 / 4 := by
  constructor
  · rintro ⟨x, _, h, hb⟩
    have hu := h true
    norm_num [output] at hu
    linarith
  · intro h
    refine ⟨1 / 4, by norm_num, ?_, by linarith⟩
    intro i
    cases i <;> norm_num [output]

end MathEconLibTest.ProductivityGain
