/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Attainment
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# The paper's synthetic difference-in-differences procedure

The fitted contrast equals the set of coefficients from actual weighted two-way
fixed-effects regressions after optimal unit and time fitting. The paper
specialization uses uniform treated and post weights, an unregularized time fit,
and the unit penalty `sqrt (N_tr * T_post) * sigmaSquared * T_pre`.
The time criterion is equation (2.3), retaining all minima allowed by footnote 3.
The optional small time penalty used in that footnote for implementation is not
part of this specialization. The unit objective omits the constant penalty on
the fixed uniform treated weights, which has no effect on its minimizers.

The noise scale pools centered donor first differences. Its divisor is
`N_co * (T_pre - 1)`, as specified in Algorithm 1, without a degrees-of-freedom
correction. Pre periods have type `Fin (n + 2)`, ensuring at least one transition.

Arkhangelsky et al., *Synthetic Difference in Differences*, equations (2.1)–(2.3),
Algorithm 1 and footnote 3:
https://www.nber.org/system/files/working_papers/w25532/w25532.pdf
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Probability
open scoped BigOperators

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Coefficients attained by regression after optimal fitting on both axes. -/
def regressionEstimates (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A)
    (r s : ℝ) : Set ℝ :=
  {β | ∃ (ω : FinDist C) (l : FinDist B) (a b : ℝ),
    unitFit ν Y r ω a ∧ timeFit π Y s l b ∧
      ∃ u v, IsRegressionMinimizer ω ν l π Y u v β}

/-- The fitted contrast procedure and the fitted regression procedure have
exactly the same attainable outputs, including when either fit has ties. -/
theorem estimates_eq_regressionEstimates (ν : FinDist I) (π : FinDist A)
    (Y : Panel C I B A) (r s : ℝ) :
    estimates ν π Y r s = regressionEstimates ν π Y r s := by
  ext θ
  constructor
  · rintro ⟨ω, l, a, b, hu, ht, rfl⟩
    exact ⟨ω, l, a, b, hu, ht, exists_regressionMinimizer_at_contrast ω ν l π Y⟩
  · rintro ⟨ω, l, a, b, hu, ht, u, v, hm⟩
    exact ⟨ω, l, a, b, hu, ht, (coefficient_eq_contrast ω ν l π Y u v θ hm).symm⟩

variable {n : ℕ}

/-- Consecutive pre-period changes among donors. -/
noncomputable def donorDifference (Y : Panel C I (Fin (n + 2)) A)
    (c : C) (t : Fin (n + 1)) : ℝ :=
  Y (.inl c) (.inl t.succ) - Y (.inl c) (.inl t.castSucc)

/-- The pooled mean over all donor first differences. -/
noncomputable def meanDonorDifference (Y : Panel C I (Fin (n + 2)) A) : ℝ :=
  (∑ c, ∑ t : Fin (n + 1), donorDifference Y c t) /
    ((Fintype.card C : ℝ) * (n + 1))

/-- Pooled squared centered donor changes, with divisor `N_co * (T_pre - 1)`. -/
noncomputable def sigmaSquared (Y : Panel C I (Fin (n + 2)) A) : ℝ :=
  (∑ c, ∑ t : Fin (n + 1), (donorDifference Y c t - meanDonorDifference Y) ^ 2) /
    ((Fintype.card C : ℝ) * (n + 1))

omit [Fintype I] [Fintype A] in
theorem sigmaSquared_nonneg (Y : Panel C I (Fin (n + 2)) A) :
    0 ≤ sigmaSquared Y := by
  unfold sigmaSquared
  positivity

/-- The coefficient of the unit-weight squared norm, including the pre-period factor. -/
noncomputable def paperRidge (Y : Panel C I (Fin (n + 2)) A) : ℝ :=
  Real.sqrt ((Fintype.card I : ℝ) * Fintype.card A) * sigmaSquared Y * (n + 2)

theorem paperRidge_nonneg (Y : Panel C I (Fin (n + 2)) A) :
    0 ≤ paperRidge Y := by
  unfold paperRidge
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sigmaSquared_nonneg Y))
    (by positivity)

omit [Fintype I] [Fintype A] in
/-- Outcomes confined to the treated post block cannot change the donor noise scale. -/
theorem sigmaSquared_treatment (Y : Panel C I (Fin (n + 2)) A) (τ : I → A → ℝ) :
    sigmaSquared (Y + treatment τ) = sigmaSquared Y := by
  simp only [sigmaSquared, meanDonorDifference, donorDifference,
    Pi.add_apply, treatment, add_zero]

theorem paperRidge_treatment (Y : Panel C I (Fin (n + 2)) A) (τ : I → A → ℝ) :
    paperRidge (Y + treatment τ) = paperRidge Y := by
  simp only [paperRidge, sigmaSquared_treatment]

variable [Nonempty I] [Nonempty A]

/-- Paper tuning and uniform treated/post averages, retaining every optimal output. -/
noncomputable def paperEstimates (Y : Panel C I (Fin (n + 2)) A) : Set ℝ :=
  estimates FinDist.uniform FinDist.uniform Y (paperRidge Y) 0

/-- The paper specialization has an output whenever the donor pool is nonempty. -/
theorem paperEstimates_nonempty [Nonempty C] (Y : Panel C I (Fin (n + 2)) A) :
    (paperEstimates Y).Nonempty :=
  estimates_nonempty FinDist.uniform FinDist.uniform Y (paperRidge Y) 0

/-- Every paper-specialized contrast output, and only such an output, is attained
by a weighted two-way fixed-effects regression after optimal fitting. -/
theorem paperEstimates_eq_regressionEstimates (Y : Panel C I (Fin (n + 2)) A) :
    paperEstimates Y =
      regressionEstimates FinDist.uniform FinDist.uniform Y (paperRidge Y) 0 :=
  estimates_eq_regressionEstimates FinDist.uniform FinDist.uniform Y (paperRidge Y) 0

/-- Adding a treated-post component translates all outputs by its uniform block mean;
the data-dependent penalty and the fitting problems remain invariant. -/
theorem paperEstimates_treatment (Y : Panel C I (Fin (n + 2)) A) (τ : I → A → ℝ) :
    paperEstimates (Y + treatment τ) =
      (fun x ↦ x + (FinDist.uniform : FinDist I).expect
        (fun i ↦ (FinDist.uniform : FinDist A).expect (τ i))) '' paperEstimates Y := by
  simp only [paperEstimates, paperRidge_treatment]
  exact estimates_treatment FinDist.uniform FinDist.uniform Y τ (paperRidge Y) 0

end MathEconLib.Examples.Econometrics.SyntheticDiD
