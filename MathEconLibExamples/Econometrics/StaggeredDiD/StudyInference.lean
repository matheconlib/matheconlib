/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Draw
public import MathEconLibExamples.Econometrics.DiDWeighted

/-!
# Pointwise intervals for a weighted study

The finite-sample results here use a separate sampling design. In each iid block,
sample one panel unit from each arm of each comparison with the stated marginal
laws. Shared observations within a block are allowed. Weights, regressions, ratios
and score bounds are fixed. Coverage is pointwise. Estimating these inputs on the
evaluation sample, simultaneous inference and the paper's bootstrap require further work.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MeasureTheory
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω K X Ξ : Type*} [Fintype Ω] [Fintype K] [Fintype X] {D : Panel Ω}

namespace Study

open Strata Adjustment

variable (S : Study D K X) (r ρ : K → X → ℝ)
variable [Fintype Ξ]

namespace Draw

variable {S} (P : S.Draw Ξ)
variable [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

/-- Pointwise finite-sample coverage when one adjustment is correct in each cell. -/
theorem coverage {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - radius ((‖U - L‖₊ / 2) ^ 2 / N) α)
        (Weighted.average S.weights (P.contribution r ρ) N z +
          radius ((‖U - L‖₊ / 2) ^ 2 / N) α)} := by
  exact Weighted.coverage S.weights P.law (P.contribution r ρ) (fun k ↦ (S.cell k).att)
    hN L U (P.expect_att r ρ valid correct) bounded hα hα'

/-- With two imperfect adjustments, add the weighted average of the products of
their uniform error bounds. The bounds must be justified separately. -/
theorem coverage_of_error_bounds {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, (S.cell k).Valid (S.cov k))
    (A B : K → ℝ) (hA : ∀ k, 0 ≤ A k)
    (hρ : ∀ k s, |ratio (marginal (S.cell k).target (S.cov k))
      (marginal (S.cell k).controls (S.cov k)) s - ρ k s| ≤ A k)
    (hr : ∀ k s, |(S.cell k).regression (S.cov k) s - r k s| ≤ B k)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α + S.weights.expect (fun k ↦ A k * B k)
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - R)
        (Weighted.average S.weights (P.contribution r ρ) N z + R)} := by
  exact Weighted.coverage_with_bias S.weights P.law (P.contribution r ρ) (fun k ↦ (S.cell k).att)
    (fun k ↦ A k * B k) hN L U (P.abs_bias_le r ρ valid A B hA hρ hr) bounded hα hα'

end Draw
end Study

end MathEconLib.Examples.Econometrics.StaggeredDiD
