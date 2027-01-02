/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Study
public import MathEconLibExamples.Econometrics.StaggeredDiD.Aggregation

/-!
# One joint draw from a weighted study

The two arms of each comparison have prescribed marginal laws. Comparisons can share
units. The expectation of the weighted score equals the observable contrast before
any identification assumptions. Identification and bounds on adjustment errors then
give separate statements about the target. Repeated sampling enters in `StudyInference`.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω K X Ξ : Type*} [Fintype Ω] [Fintype K] [Fintype X] {D : Panel Ω}

namespace Study

open Strata Adjustment

variable (S : Study D K X) (r ρ : K → X → ℝ)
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

/-- For a single valid comparison, its bias depends only on its own adjustment. -/
theorem bias_of_valid (k : K) (valid : (S.cell k).Valid (S.cov k)) :
    P.law.expect (P.contribution r ρ k) - (S.cell k).att =
      remainder (marginal (S.cell k).target (S.cov k))
        (marginal (S.cell k).controls (S.cov k)) ((S.cell k).regression (S.cov k)) (r k) (ρ k) := by
  rw [P.expect_contribution, Comparison.adjusted_eq _ _ valid, add_sub_cancel_left]

/-- The expected contribution differs from the ATT by the population remainder. -/
theorem bias (valid : ∀ k, (S.cell k).Valid (S.cov k)) (k : K) :
    P.law.expect (P.contribution r ρ k) - (S.cell k).att =
      remainder (marginal (S.cell k).target (S.cov k))
        (marginal (S.cell k).controls (S.cov k)) ((S.cell k).regression (S.cov k)) (r k) (ρ k) := by
  exact P.bias_of_valid r ρ k (valid k)

omit [Fintype X] in
/-- The block score averages to the observable contrast under the marginal laws alone. -/
theorem expect_score :
    P.law.expect (Weighted.score S.weights (P.contribution r ρ)) = S.contrast r ρ :=
  Weighted.score_expect _ _ _ _ (P.expect_contribution r ρ)

/-- Under identification, each contribution is centered at its own group-time effect. -/
theorem expect_att (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ) (k : K) :
    P.law.expect (P.contribution r ρ k) = (S.cell k).att :=
  (P.expect_contribution r ρ k).trans ((S.cell k).dr_eq_att _ (valid k) _ _ (correct k))

/-- The expected weighted contribution identifies the target before replication. -/
theorem unbiased (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ) :
    P.law.expect (Weighted.score S.weights (P.contribution r ρ)) = S.target :=
  (P.expect_score r ρ).trans (S.identified r ρ valid correct)

/-- Error bounds on control support suffice for each comparison’s bias. -/
theorem abs_bias_le_of_support (valid : ∀ k, (S.cell k).Valid (S.cov k))
    (A B : K → ℝ) (hA : ∀ k, 0 ≤ A k)
    (hρ : ∀ k s, 0 < marginal (S.cell k).controls (S.cov k) s →
      |ratio (marginal (S.cell k).target (S.cov k))
      (marginal (S.cell k).controls (S.cov k)) s - ρ k s| ≤ A k)
    (hr : ∀ k s, 0 < marginal (S.cell k).controls (S.cov k) s →
      |(S.cell k).regression (S.cov k) s - r k s| ≤ B k) (k : K) :
    |P.law.expect (P.contribution r ρ k) - (S.cell k).att| ≤ A k * B k := by
  rw [P.bias r ρ valid k]
  exact abs_remainder_le_of_support _ _ _ _ _ (valid k).overlap (hA k) (hρ k) (hr k)

/-- Uniform errors in the two adjustments bound the bias of each cell by their product. -/
theorem abs_bias_le (valid : ∀ k, (S.cell k).Valid (S.cov k))
    (A B : K → ℝ) (hA : ∀ k, 0 ≤ A k)
    (hρ : ∀ k s, |ratio (marginal (S.cell k).target (S.cov k))
      (marginal (S.cell k).controls (S.cov k)) s - ρ k s| ≤ A k)
    (hr : ∀ k s, |(S.cell k).regression (S.cov k) s - r k s| ≤ B k) (k : K) :
    |P.law.expect (P.contribution r ρ k) - (S.cell k).att| ≤ A k * B k := by
  exact P.abs_bias_le_of_support r ρ valid A B hA (fun k s _ ↦ hρ k s) (fun k s _ ↦ hr k s) k

end Draw
end Study

end MathEconLib.Examples.Econometrics.StaggeredDiD
