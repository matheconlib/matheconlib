/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Draw
public import MathEconLibExamples.Econometrics.DiDWeighted
import MathEconLibExamples.Econometrics.DiDSensitivity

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

/-- Pointwise coverage when each positive-weight comparison is valid and either
the weights balance or the regression is correct in each of its strata. -/
theorem coverage_of_support {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, 0 < S.weights k → (S.cell k).Valid (S.cov k))
    (correct : ∀ k, 0 < S.weights k → ∀ s,
      marginal (S.cell k).controls (S.cov k) s * ρ k s = marginal (S.cell k).target (S.cov k) s ∨
        r k s = (S.cell k).regression (S.cov k) s)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - radius ((‖U - L‖₊ / 2) ^ 2 / N) α)
        (Weighted.average S.weights (P.contribution r ρ) N z +
          radius ((‖U - L‖₊ / 2) ^ 2 / N) α)} := by
  have hzero (k : K) (hk : 0 < S.weights k) :
      P.law.expect (P.contribution r ρ k) - (S.cell k).att ∈ Set.Icc (0 : ℝ) 0 := by
    rw [P.bias_of_valid r ρ k (valid k hk), remainder_zero_of_stratum _ _ _ _ _ (correct k hk)]
    exact ⟨le_rfl, le_rfl⟩
  simpa only [Study.target, FinDist.expect_const, sub_zero] using
    Weighted.coverage_of_bias_interval S.weights P.law (P.contribution r ρ)
      (fun k ↦ (S.cell k).att) (fun _ ↦ 0) (fun _ ↦ 0) hN L U hzero bounded hα hα'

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
  refine P.coverage_of_support r ρ hN L U (fun k _ ↦ valid k) ?_ bounded hα hα'
  intro k _ s
  exact (correct k).elim (fun hr ↦ .inr (congrFun hr s)) (fun hρ ↦ .inl (hρ s))

/-- Signed bounds on true minus fitted control means give asymmetric confidence endpoints.
Each stratum contributes its mass imbalance times its regression error. Each comparison
needs validity and error bounds only when its study weight is positive. -/
theorem coverage_of_regression_bounds {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, 0 < S.weights k → (S.cell k).Valid (S.cov k)) (l u : K → X → ℝ)
    (hr : ∀ k, 0 < S.weights k →
      (S.cell k).regression (S.cov k) - r k ∈ Set.Icc (l k) (u k))
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let d := fun k s ↦ marginal (S.cell k).target (S.cov k) s -
      marginal (S.cell k).controls (S.cov k) s * ρ k s
    let lo := fun k ↦ ∑ s, min (d k s * l k s) (d k s * u k s)
    let hi := fun k ↦ ∑ s, max (d k s * l k s) (d k s * u k s)
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - R - S.weights.expect hi)
        (Weighted.average S.weights (P.contribution r ρ) N z + R - S.weights.expect lo)} := by
  intro d lo hi R
  refine Weighted.coverage_of_bias_interval S.weights P.law (P.contribution r ρ)
    (fun k ↦ (S.cell k).att) lo hi hN L U ?_ bounded hα hα'
  intro k hk
  rw [P.bias_of_valid r ρ k (valid k hk)]
  have he := hr k hk
  have himage := image_remainder_of_le (marginal (S.cell k).target (S.cov k))
    (marginal (S.cell k).controls (S.cov k)) ((S.cell k).regression (S.cov k)) (ρ k)
    (l k) (u k) (he.1.trans he.2)
  exact (Set.ext_iff.mp himage _).mp ⟨r k, he, rfl⟩

/-- A stratum-specific error bound only matters where the supplied weights fail
to balance. The radius adds the resulting bias bound to the sampling radius. -/
theorem coverage_of_imbalance {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, (S.cell k).Valid (S.cov k)) (B : K → X → ℝ)
    (hr : ∀ k s, marginal (S.cell k).controls (S.cov k) s * ρ k s ≠
      marginal (S.cell k).target (S.cov k) s →
      |(S.cell k).regression (S.cov k) s - r k s| ≤ B k s)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let δ := fun k ↦ ∑ s, |marginal (S.cell k).target (S.cov k) s -
      marginal (S.cell k).controls (S.cov k) s * ρ k s| * B k s
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α + S.weights.expect δ
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - R)
        (Weighted.average S.weights (P.contribution r ρ) N z + R)} := by
  intro δ R
  refine Weighted.coverage_with_bias S.weights P.law (P.contribution r ρ)
    (fun k ↦ (S.cell k).att) δ hN L U (fun k ↦ ?_) bounded hα hα'
  rw [P.bias r ρ valid k]
  exact abs_remainder_le_of_imbalance _ _ _ _ _ _ (hr k)

/-- Fixed-input pointwise coverage with nuisance error bounds on control support.
The sampling assumptions and the bound on the entire block score are unchanged. -/
theorem coverage_of_error_bounds_of_support {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (valid : ∀ k, (S.cell k).Valid (S.cov k))
    (A B : K → ℝ) (hA : ∀ k, 0 ≤ A k)
    (hρ : ∀ k s, 0 < marginal (S.cell k).controls (S.cov k) s →
      |ratio (marginal (S.cell k).target (S.cov k))
      (marginal (S.cell k).controls (S.cov k)) s - ρ k s| ≤ A k)
    (hr : ∀ k s, 0 < marginal (S.cell k).controls (S.cov k) s →
      |(S.cell k).regression (S.cov k) s - r k s| ≤ B k)
    (bounded : ∀ᵐ z ∂P.law.toMeasure, Weighted.score S.weights (P.contribution r ρ) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α + S.weights.expect (fun k ↦ A k * B k)
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | S.target ∈ Set.Icc
        (Weighted.average S.weights (P.contribution r ρ) N z - R)
        (Weighted.average S.weights (P.contribution r ρ) N z + R)} := by
  exact Weighted.coverage_with_bias S.weights P.law (P.contribution r ρ) (fun k ↦ (S.cell k).att)
    (fun k ↦ A k * B k) hN L U (P.abs_bias_le_of_support r ρ valid A B hA hρ hr) bounded hα hα'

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
  exact P.coverage_of_error_bounds_of_support r ρ hN L U valid A B hA
    (fun k s _ ↦ hρ k s) (fun k s _ ↦ hr k s) bounded hα hα'

end Draw
end Study

end MathEconLib.Examples.Econometrics.StaggeredDiD
