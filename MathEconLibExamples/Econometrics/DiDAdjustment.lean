/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Econometrics.Adjustment.AugmentedMean
import MathEconLib.Probability.FinDist.Measure
import MathEconLibExamples.Econometrics.DualRepresentation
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

The score subtracts the adjusted control mean. Its error therefore has the opposite sign
from the error in `MathEconLib.Adjustment.augmentedMean`. We apply its finite-stratum
identities to the two covariate laws. Under overlap the cell moments and weighted total
from `DualRepresentation` also give a linear moment representation of this remainder.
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

open MathEconLib.Examples.Econometrics.DualRepresentation

-- Swapping the candidate and true regressions gives the sign of the DiD remainder.
private theorem remainder_eq_augmented (p q : FinDist X) (b r ρ : X → ℝ) :
    remainder p q b r ρ =
      total p b + total ρ (cellMoments q r - cellMoments q b) - total p r := by
  rw [Identification.augmented_sub_eq]
  change _ = ∑ x, p x * (b x - r x) - ∑ x, ρ x * (q x * (b x - r x))
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

open MathEconLib.Adjustment MeasureTheory

private theorem cellMass [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : FinDist X) (x : X) : p.toMeasure.real {x} = p x := by
  rw [measureReal_def, FinDist.toMeasure, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x)]
  exact ENNReal.toReal_ofReal (p.nonneg x)

-- The outcome on the covariate space is already the conditional mean, so the
-- residual is zero. Subtracting the adjusted control arm reverses the sign.
private theorem controlError_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : FinDist X) (b r ρ : X → ℝ) :
    augmentedMean p.toMeasure q.toMeasure id b r ρ - ∑ x, p.toMeasure.real {x} • b x =
      -remainder p q b r ρ := by
  rw [augmentedMean_sub_eq_sum (m := b) measurable_id.aemeasurable (by simp) .of_finite]
  simp only [Measure.map_id, cellMass, smul_eq_mul, remainder, ← Finset.sum_neg_distrib,
    ← neg_mul, neg_sub]

/-- The score differs from the target contrast by a product of nuisance errors. -/
theorem score_eq (p q : FinDist X) (a b r ρ : X → ℝ) :
    score p q a b r ρ = p.expect (a - b) + remainder p q b r ρ := by
  let : MeasurableSpace X := ⊤
  have he := controlError_eq p q b r ρ
  simp only [augmentedMean, id_eq, smul_eq_mul, ← FinDist.expect_eq_integral, cellMass] at he
  rw [show ∑ x, p x * b x = p.expect b by
    simp only [FinDist.expect_eq_sum, FinDist.pmf_eq_coe, smul_eq_mul]] at he
  have sub (f : X → ℝ) : p.expect (a - f) = p.expect a - p.expect f := FinDist.expect_sub p a f
  rw [score, sub, sub]
  linarith only [he]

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

/-- The remainder vanishes if every stratum has balanced weights or a correct regression.
This condition, suggested by Tetsuya Kaji in #2008, does not require overlap. -/
theorem remainder_zero_of_stratum (p q : FinDist X) (b r ρ : X → ℝ)
    (h : ∀ x, q x * ρ x = p x ∨ r x = b x) : remainder p q b r ρ = 0 := by
  let : MeasurableSpace X := ⊤
  rw [← neg_eq_zero, ← controlError_eq, sub_eq_zero]
  apply augmentedMean_eq_sum (m := b) measurable_id.aemeasurable (by simp) .of_finite
  simpa only [Measure.map_id, cellMass] using h

/-- Either a correct control regression or exact balancing eliminates the remainder. -/
theorem remainder_zero (p q : FinDist X) (b r ρ : X → ℝ)
    (h : r = b ∨ ∀ x, q x * ρ x = p x) : remainder p q b r ρ = 0 := by
  apply remainder_zero_of_stratum
  intro x
  exact h.elim (fun hr ↦ .inr (congrFun hr x)) (fun hρ ↦ .inl (hρ x))

/-- Regression adjustment averages both conditional changes under the target law. -/
theorem regressionAdjustment_eq (p : FinDist X) (a b : X → ℝ) :
    p.expect a - p.expect b = p.expect (a - b) :=
  (FinDist.expect_sub p a b).symm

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
  have hfactor : total (ratio p q) ∘ₗ cellMoments q = total p :=
    total_comp_cellMoments fun x ↦ (mul_comm _ _).trans (balance p q h x)
  rw [remainder_eq_augmented, Identification.augmented_sub_eq_of_comp_eq hfactor]
  change ∑ x, ratio p q x * (q x * (b x - r x)) - ∑ x, ρ x * (q x * (b x - r x)) = _
  rw [← Finset.sum_sub_distrib, FinDist.expect_eq_sum]
  simp only [FinDist.pmf_eq_coe, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Only unbalanced strata need an error bound. -/
theorem abs_remainder_le_of_imbalance (p q : FinDist X) (b r ρ B : X → ℝ)
    (hr : ∀ x, q x * ρ x ≠ p x → |b x - r x| ≤ B x) :
    |remainder p q b r ρ| ≤ ∑ x, |p x - q x * ρ x| * B x := by
  let : MeasurableSpace X := ⊤
  rw [← Real.norm_eq_abs, ← norm_neg, ← controlError_eq]
  refine (norm_augmentedMean_sub_sum_le (m := b) (B := B)
    measurable_id.aemeasurable (by simp) .of_finite ?_).trans_eq ?_
  · simpa only [Measure.map_id, cellMass, Real.norm_eq_abs] using hr
  · simp only [Measure.map_id, cellMass, abs_sub_comm]

/-- Under overlap, only positive control mass matters for both uniform error bounds. -/
theorem abs_remainder_le_of_support (p q : FinDist X) (b r ρ : X → ℝ) (h : Overlap p q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ x, 0 < q x → |ratio p q x - ρ x| ≤ A)
    (hr : ∀ x, 0 < q x → |b x - r x| ≤ B) :
    |remainder p q b r ρ| ≤ A * B := by
  have hs (x : X) (hx : q x * ρ x ≠ p x) : 0 < q x := by
    by_contra! hn
    have hz := le_antisymm hn (q.nonneg x)
    exact hx (by rw [← balance p q h x, hz, zero_mul, zero_mul])
  refine (abs_remainder_le_of_imbalance p q b r ρ (fun _ ↦ B)
    (fun x hx ↦ hr x (hs x hx))).trans ?_
  calc
    _ ≤ ∑ x, q x * (A * B) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have he : p x - q x * ρ x = q x * (ratio p q x - ρ x) := by
        rw [mul_sub, balance p q h x]
      have hq : 0 ≤ q x := q.nonneg x
      rw [he, abs_mul, abs_of_nonneg hq, mul_assoc]
      rcases hq.eq_or_lt with hz | hx
      · simp [show q x = 0 from hz.symm]
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hρ x hx) le_rfl ((abs_nonneg _).trans (hr x hx)) hA) hq
    _ = A * B := by
      simpa only [FinDist.expect_eq_sum, FinDist.pmf_eq_coe, smul_eq_mul]
        using q.expect_const (A * B)

/-- Uniform bounds on both nuisance errors give a product bound on population bias. -/
theorem abs_remainder_le (p q : FinDist X) (b r ρ : X → ℝ) (h : Overlap p q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ x, |ratio p q x - ρ x| ≤ A) (hr : ∀ x, |b x - r x| ≤ B) :
    |remainder p q b r ρ| ≤ A * B := by
  exact abs_remainder_le_of_support p q b r ρ h hA (fun x _ ↦ hρ x) (fun x _ ↦ hr x)

/-- The same product bound controls the augmented score's error. -/
theorem abs_score_sub_le (p q : FinDist X) (a b r ρ : X → ℝ) (h : Overlap p q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ x, |ratio p q x - ρ x| ≤ A) (hr : ∀ x, |b x - r x| ≤ B) :
    |score p q a b r ρ - p.expect (a - b)| ≤ A * B := by
  rw [score_eq, add_sub_cancel_left]
  exact abs_remainder_le p q b r ρ h hA hρ hr

end MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment
