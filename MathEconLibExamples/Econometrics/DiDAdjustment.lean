/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Identification.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite covariate adjustment within a DiD comparison

Fix a prespecified cohort, baseline, follow-up and admissible control group. The finite
laws `p` and `q` describe covariates in the target and control arms. `a` and `b` are their
conditional mean outcome changes. Population or sampling weights, if desired, must
already be incorporated into these laws and means. The adjusted contrast is
`p.expect (a - b)`. Its interpretation as an ATT requires consistency, clean treatment
windows and conditional parallel trends, which are separate identification premises.

The score decomposition isolates the product of regression and density-ratio errors.
Correctness of either nuisance suffices at the population level. One-sided support
inclusion suffices for the exact finite identities.
The propensity calculation uses a target prior share strictly between zero and one
within the two-arm comparison, and explicitly treats zero-mass covariate cells.
These results do not establish inference with estimated nuisances.

## References

Baker, Callaway, Cunningham, Goodman-Bacon and Sant'Anna (2026),
[Difference-in-Differences Designs: A Practitioner's Guide](https://psantanna.com/files/DiD_JEL.pdf),
Section 4 and Section 5.2.5 (PDF pages 49–50). This module proves the population algebra.
`DiDComparison` supplies the causal interpretation under explicit assumptions.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment

variable {X : Type*} [Fintype X]

/-- The population augmented score for arm mean changes and candidate nuisances. -/
noncomputable def score (p q : FinDist X) (a b r ρ : X → ℝ) : ℝ :=
  p.expect (a - r) - q.expect (fun x ↦ ρ x * (b x - r x))

/-- The exact error relative to the covariate-adjusted contrast. -/
noncomputable def remainder (p q : FinDist X) (b r ρ : X → ℝ) : ℝ :=
  ∑ x, (p x - q x * ρ x) * (b x - r x)

private noncomputable def weightedSum (w : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x, w x • LinearMap.proj x

private theorem weightedSum_apply (w f : X → ℝ) :
    weightedSum w f = ∑ x, w x * f x := by
  simp [weightedSum, LinearMap.sum_apply, smul_eq_mul]

private noncomputable def cellMoments (q : FinDist X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  LinearMap.pi fun x ↦ q x • LinearMap.proj x

private theorem cellMoments_apply (q : FinDist X) (f : X → ℝ) (x : X) :
    cellMoments q f x = q x * f x := by
  simp [cellMoments, smul_eq_mul]

-- Swapping the candidate and true regressions gives the sign of the DiD remainder.
private theorem remainder_eq_augmented (p q : FinDist X) (b r ρ : X → ℝ) :
    remainder p q b r ρ =
      weightedSum p b + weightedSum ρ (cellMoments q r - cellMoments q b) - weightedSum p r := by
  rw [Identification.augmented_sub_eq]
  simp only [remainder, LinearMap.sub_apply, LinearMap.comp_apply, weightedSum_apply,
    cellMoments_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- The score differs from the target contrast by a product of nuisance errors. -/
theorem score_eq (p q : FinDist X) (a b r ρ : X → ℝ) :
    score p q a b r ρ = p.expect (a - b) + remainder p q b r ρ := by
  rw [remainder_eq_augmented]
  simp only [score, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, smul_eq_mul, weightedSum_apply,
    cellMoments_apply, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Every target-supported covariate cell is also represented in the control arm. -/
def Overlap (p q : FinDist X) : Prop := ∀ x, 0 < p x → 0 < q x

/-- The target-to-control covariate density ratio, zero when the denominator is zero. -/
noncomputable def ratio (p q : FinDist X) (x : X) : ℝ := p x / q x

/-- Overlap makes density-ratio reweighting balance every covariate cell. -/
theorem balance (p q : FinDist X) (h : Overlap p q) (x : X) :
    q x * ratio p q x = p x := by
  by_cases hq : q x = 0
  · have hp : p x = 0 := by
      apply le_antisymm _ (p.nonneg x)
      by_contra hp
      have := h x (lt_of_not_ge hp)
      simp [hq] at this
    simp [ratio, hq, hp]
  · exact mul_div_cancel₀ (p x) hq

/-- Either a correct control regression or exact balancing eliminates the remainder. -/
theorem remainder_zero (p q : FinDist X) (b r ρ : X → ℝ)
    (h : r = b ∨ ∀ x, q x * ρ x = p x) : remainder p q b r ρ = 0 := by
  rcases h with rfl | h
  · simp [remainder]
  · simp [remainder, h]

/-- Regression adjustment averages both conditional changes under the target law. -/
theorem regressionAdjustment_eq (p : FinDist X) (a b : X → ℝ) :
    p.expect a - p.expect b = p.expect (a - b) := by
  simp only [FinDist.expect_eq_sum, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Correct regression or exact balancing suffices for the augmented score. -/
theorem doublyRobust_eq (p q : FinDist X) (a b r ρ : X → ℝ)
    (h : r = b ∨ ∀ x, q x * ρ x = p x) :
    score p q a b r ρ = p.expect (a - b) := by
  rw [score_eq, remainder_zero p q b r ρ h, add_zero]

/-- A correct control regression gives regression adjustment for any candidate weights. -/
theorem score_regression_eq (p q : FinDist X) (a b ρ : X → ℝ) :
    score p q a b b ρ = p.expect a - p.expect b := by
  rw [doublyRobust_eq p q a b b ρ (.inl rfl), regressionAdjustment_eq]

/-- Overlap and the true density ratio suffice for any candidate regression. -/
theorem score_ratio_eq (p q : FinDist X) (a b r : X → ℝ) (h : Overlap p q) :
    score p q a b r (ratio p q) = p.expect (a - b) :=
  doublyRobust_eq p q a b r _ (.inr (balance p q h))

/-- Inverse-probability weighting is the score with zero regression. -/
theorem inverseProbability_eq (p q : FinDist X) (a b : X → ℝ) (h : Overlap p q) :
    p.expect a - q.expect (fun x ↦ ratio p q x * b x) = p.expect (a - b) := by
  simpa [score] using score_ratio_eq p q a b 0 h

/-- Density-ratio weights have unit expectation under the control law. -/
theorem expect_ratio (p q : FinDist X) (h : Overlap p q) :
    q.expect (ratio p q) = 1 := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf_eq_coe, balance p q h]
  exact p.sum_one

/-- Posterior target propensity in the two-arm population with target prior share `π`.
The totalized value in a cell absent from both arms is zero. -/
noncomputable def propensity (p q : FinDist X) (π : ℝ) (x : X) : ℝ :=
  π * p x / (π * p x + (1 - π) * q x)

/-- Propensity odds equal prior odds times the density ratio, including null cells. -/
theorem propensity_odds_eq (p q : FinDist X) {π : ℝ} (hπ : 0 < π) (hπ1 : π < 1)
    (h : Overlap p q) (x : X) :
    propensity p q π x / (1 - propensity p q π x) =
      (π / (1 - π)) * ratio p q x := by
  by_cases hq : q x = 0
  · have hp : p x = 0 := by
      have hb := balance p q h x
      simpa [hq] using hb.symm
    simp [propensity, ratio, hq, hp]
  · have hqpos : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hq)
    have hπc : 0 < 1 - π := sub_pos.mpr hπ1
    have hm : 0 < π * p x + (1 - π) * q x :=
      add_pos_of_nonneg_of_pos (mul_nonneg hπ.le (p.nonneg x)) (mul_pos hπc hqpos)
    have hc : 1 - π * p x / (π * p x + (1 - π) * q x) ≠ 0 := by
      apply ne_of_gt
      apply sub_pos.mpr
      apply (div_lt_one hm).mpr
      linarith [mul_pos hπc hqpos]
    unfold propensity ratio
    field_simp
    ring

/-- The control-arm normalizing constant for posterior odds is the prior odds. -/
theorem expect_propensity_odds (p q : FinDist X) {π : ℝ}
    (hπ : 0 < π) (hπ1 : π < 1) (h : Overlap p q) :
    q.expect (fun x ↦ propensity p q π x / (1 - propensity p q π x)) =
      π / (1 - π) := by
  simp_rw [propensity_odds_eq p q hπ hπ1 h]
  change q.expect ((π / (1 - π)) • ratio p q) = _
  rw [FinDist.expect_smul, expect_ratio p q h, smul_eq_mul, mul_one]

/-- Normalized posterior propensity odds are precisely the covariate density ratio. -/
theorem normalized_propensity_odds_eq (p q : FinDist X) {π : ℝ}
    (hπ : 0 < π) (hπ1 : π < 1) (h : Overlap p q) (x : X) :
    (propensity p q π x / (1 - propensity p q π x)) /
      q.expect (fun y ↦ propensity p q π y / (1 - propensity p q π y)) =
        ratio p q x := by
  rw [propensity_odds_eq p q hπ hπ1 h, expect_propensity_odds p q hπ hπ1 h]
  exact mul_div_cancel_left₀ _ (div_ne_zero hπ.ne' (sub_pos.mpr hπ1).ne')

/-- Under overlap the remainder is the control expectation of two nuisance errors. -/
theorem remainder_eq_expect (p q : FinDist X) (b r ρ : X → ℝ) (h : Overlap p q) :
    remainder p q b r ρ = q.expect (fun x ↦ (ratio p q x - ρ x) * (b x - r x)) := by
  have hfactor : weightedSum (ratio p q) ∘ₗ cellMoments q = weightedSum p := by
    ext f
    simp only [LinearMap.comp_apply, weightedSum_apply, cellMoments_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_left_comm, ← mul_assoc, balance p q h x]
  rw [remainder_eq_augmented, Identification.augmented_sub_eq_of_comp_eq hfactor]
  simp only [LinearMap.sub_apply, weightedSum_apply, cellMoments_apply, Pi.sub_apply,
    FinDist.expect_eq_sum, FinDist.pmf_eq_coe, smul_eq_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Uniform bounds on both nuisance errors give a product bound on population bias. -/
theorem abs_remainder_le (p q : FinDist X) (b r ρ : X → ℝ) (h : Overlap p q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ x, |ratio p q x - ρ x| ≤ A) (hr : ∀ x, |b x - r x| ≤ B) :
    |remainder p q b r ρ| ≤ A * B := by
  rw [remainder_eq_expect p q b r ρ h]
  have hb := q.abs_expect_sub_le_of_forall
    (fun x ↦ (ratio p q x - ρ x) * (b x - r x)) (fun _ ↦ 0)
    (C := A * B) (fun x ↦ by
      simp only [sub_zero, abs_mul]
      exact mul_le_mul (hρ x) (hr x) (abs_nonneg _) hA)
  simpa only [FinDist.expect_const, sub_zero] using hb

/-- The same product bound controls the augmented score's error. -/
theorem abs_score_sub_le (p q : FinDist X) (a b r ρ : X → ℝ) (h : Overlap p q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ x, |ratio p q x - ρ x| ≤ A) (hr : ∀ x, |b x - r x| ≤ B) :
    |score p q a b r ρ - p.expect (a - b)| ≤ A * B := by
  rw [score_eq, add_sub_cancel_left]
  exact abs_remainder_le p q b r ρ h hA hρ hr

end MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment
