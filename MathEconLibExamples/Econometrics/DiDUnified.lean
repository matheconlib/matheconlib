/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDComparison
public import MathEconLibExamples.Econometrics.DiDEventStudy
public import MathEconLibExamples.Econometrics.DiDWeighted

/-!
# From adjusted comparisons to a weighted DiD study

Following Baker, Callaway, Cunningham, Goodman-Bacon and Sant'Anna (2026),
[Difference-in-Differences Designs: A Practitioner's Guide](https://psantanna.com/files/DiD_JEL.pdf),
Sections 5.2.4–5.2.5, specify the target as a convex average of group-time effects.
The index can select one group, a calendar date or a post-adoption event time.
The caller specifies the index set, any balancing rule and the population weights.
A cell may use its own baseline, control pool and covariates.
The target weights are distinct from the density ratios used inside each cell.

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

/-- A collection of comparisons on one population, with prespecified convex weights. -/
structure Study (D : Panel Ω) (K X : Type*) [Fintype K] where
  cell : K → Comparison D
  cov : K → Ω → X
  weights : FinDist K

namespace Study

open Strata Adjustment

variable (S : Study D K X)

/-- The target is defined using potential outcomes, independently of how it is estimated. -/
def target : ℝ := S.weights.expect (fun k ↦ (S.cell k).att)

/-- A fixed regression and a fixed density ratio for each cell. -/
def contrast (r ρ : K → X → ℝ) : ℝ :=
  S.weights.expect (fun k ↦ (S.cell k).adjusted (S.cov k) (r k) (ρ k))

/-- Either nuisance can be correct. Which one is correct may differ across cells. -/
def Correct (r ρ : K → X → ℝ) : Prop :=
  ∀ k, r k = (S.cell k).regression (S.cov k) ∨
    ∀ s, marginal (S.cell k).controls (S.cov k) s * ρ k s =
      marginal (S.cell k).target (S.cov k) s

variable (r ρ : K → X → ℝ)

/-- Identification of a fixed weighted ATT by doubly robust population comparisons. -/
theorem identified (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ) :
    S.contrast r ρ = S.target := by
  apply congrArg S.weights.expect
  funext k
  exact (S.cell k).dr_eq_att _ (valid k) _ _ (correct k)

variable [Fintype Ξ]

/-- Joint sampling law for a single block. Equality against every test function
specifies the two marginal draws in each comparison. -/
structure Draw (S : Study D K X) (Ξ : Type*) [Fintype Ξ] where
  law : FinDist Ξ
  T : K → Ξ → Ω
  C : K → Ξ → Ω
  treated : ∀ k (f : Ω → ℝ), law.expect (fun z ↦ f (T k z)) = (S.cell k).target.expect f
  control : ∀ k (f : Ω → ℝ), law.expect (fun z ↦ f (C k z)) = (S.cell k).controls.expect f

namespace Draw

variable {S} (P : S.Draw Ξ)

/-- The contribution of a sampled pair of panel units in one comparison. -/
def contribution (k : K) (z : Ξ) : ℝ :=
  let residual := fun i ↦ (S.cell k).change i - r k (S.cov k i)
  residual (P.T k z) - ρ k (S.cov k (P.C k z)) * residual (P.C k z)

omit [Fintype X] in
/-- Even when untreated trends differ, the sampling law centers the contribution
at its observable population contrast. -/
theorem expect_contribution (k : K) :
    P.law.expect (P.contribution r ρ k) =
      (S.cell k).adjusted (S.cov k) (r k) (ρ k) := by
  unfold Comparison.adjusted
  rw [← P.treated k, ← P.control k]
  exact (regressionAdjustment_eq P.law _ _).symm

/-- The expected contribution differs from the ATT by the population remainder. -/
theorem bias (valid : ∀ k, (S.cell k).Valid (S.cov k)) (k : K) :
    P.law.expect (P.contribution r ρ k) - (S.cell k).att =
      remainder (marginal (S.cell k).target (S.cov k))
        (marginal (S.cell k).controls (S.cov k)) ((S.cell k).regression (S.cov k)) (r k) (ρ k) := by
  rw [P.expect_contribution, Comparison.adjusted_eq _ _ (valid k), add_sub_cancel_left]

/-- The expected weighted contribution identifies the target before replication. -/
theorem unbiased (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ) :
    P.law.expect (Weighted.score S.weights (P.contribution r ρ)) = S.target := by
  rw [← S.identified r ρ valid correct]
  exact Weighted.score_expect _ _ _ _ (P.expect_contribution r ρ)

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
  apply Weighted.coverage S.weights P.law (P.contribution r ρ) (fun k ↦ (S.cell k).att)
    hN L U _ bounded hα hα'
  intro k
  rw [P.expect_contribution]
  exact (S.cell k).dr_eq_att _ (valid k) _ _ (correct k)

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
  apply Weighted.coverage_with_bias S.weights P.law (P.contribution r ρ) (fun k ↦ (S.cell k).att)
    (fun k ↦ A k * B k) hN L U _ bounded hα hα'
  intro k
  rw [P.bias r ρ valid k]
  exact abs_remainder_le _ _ _ _ _ (valid k).overlap (hA k) (hρ k) (hr k)

end Draw
end Study

namespace EventStudy

variable {G : Finset ℤ} {lag : ℕ} (S : EventStudy D G lag) (w : FinDist G)

/-- A single event time is a study indexed by cohorts, with one control cohort per cell. -/
def asStudy : Study D G Unit where
  cell g := Comparison.single (S.window g) (S.target_pos g) (S.control_pos g)
  cov _ _ := ()
  weights := w

/-- The earlier event-time estimand is the target of this special case. -/
theorem asStudy_target :
    (S.asStudy w).target =
      w.expect (fun g ↦ effect D (some g.val) (S.target_pos g) (g.val + lag)) := rfl

/-- With a zero regression and unit weights the original event-time contrasts are recovered. -/
theorem asStudy_contrast :
    (S.asStudy w).contrast 0 1 = w.expect S.contrast := by
  apply congrArg w.expect
  funext g
  simp only [asStudy, Comparison.adjusted, Comparison.single, Comparison.change,
    Comparison.target, Comparison.controls, contrast, mean, window,
    FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_ite, Finset.sum_filter,
    Pi.zero_apply, Pi.one_apply, Pi.sub_apply, sub_zero, one_mul, Set.mem_ofPred_eq,
    smul_eq_mul, sub_right_inj]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : D.cohort i = S.control g <;> simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : D.cohort i = S.control g <;> simp [h]

end EventStudy

end MathEconLib.Examples.Econometrics.StaggeredDiD
