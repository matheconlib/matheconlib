/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polynomial jets for the symmetric two-type mixed-logit inverse

The menu includes the outside option, whose characteristic is zero. Shares are
held fixed. Write `a = γ / 2`. The posterior equation is
`∑ j, s j * tanh (a + σ * x j) = 0`, and the utility correction is
`log (cosh a) - log (cosh (a + σ * x j))`.

This file proves exact polynomial identities for the cubic tanh jet and quartic
log-cosh jet. Normalized shares imply cancellation of the linear and cubic
posterior coefficients at `a = -m * σ + m₃ * σ^3 / 3`. Substitution into the
log-cosh jet yields the quadratic and quartic utility coefficients, with an
explicit polynomial remainder divisible by `σ^6`.

These are algebraic jet identities, not a proof that the actual posterior root
has this expansion. Analytic Taylor remainder bounds and control of the root
error remain separate obligations. Nonnegative shares are not needed for these
algebraic identities; the application additionally requires interior shares.

A separate exact counterexample evaluates actual binary logit probabilities:
at sigma four the fourth-order utility predicts a share strictly below one
quarter. Thus the fourth-order polynomial is not a globally exact inverse.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitExpansion

open scoped BigOperators

variable {J : Type*} [Fintype J]

/-- Share-weighted mean, including the outside option. -/
noncomputable def mean (s x : J → ℝ) : ℝ := ∑ j, s j * x j

/-- Third central moment, with the same full-menu weights. -/
noncomputable def thirdMoment (s x : J → ℝ) : ℝ :=
  ∑ j, s j * (x j - mean s x) ^ 3

/-- Cubic polynomial jet of tanh at zero. -/
noncomputable def tanhJet (z : ℝ) : ℝ := z - z ^ 3 / 3

/-- Quartic polynomial jet of log cosh at zero. -/
noncomputable def logCoshJet (z : ℝ) : ℝ := z ^ 2 / 2 - z ^ 4 / 12

/-- Matched cubic polynomial for half the normalized log posterior odds. -/
noncomputable def halfRootJet (s x : J → ℝ) (σ : ℝ) : ℝ :=
  -mean s x * σ + thirdMoment s x / 3 * σ ^ 3

/-- Quadratic correction to homogeneous-logit inversion. -/
noncomputable def quadraticCoefficient (m x : ℝ) : ℝ := x * (m - x / 2)

/-- Quartic correction to homogeneous-logit inversion. -/
noncomputable def quarticCoefficient (m m₃ x : ℝ) : ℝ :=
  ((x - m) ^ 4 - m ^ 4) / 12 - x * m₃ / 3

/-- Exact remainder after substituting a cubic argument into the tanh jet. -/
noncomputable def posteriorRemainder (y c σ : ℝ) : ℝ :=
  -y ^ 2 * c - y * c ^ 2 * σ ^ 2 - c ^ 3 * σ ^ 4 / 3

/-- Exact remainder after substituting the matched root into log-cosh jets. -/
noncomputable def utilityRemainder (m m₃ x σ : ℝ) : ℝ :=
  ((x - m) ^ 3 + m ^ 3) * (m₃ / 3) / 3 +
    ((x - m) ^ 2 - m ^ 2) * (m₃ / 3) ^ 2 * σ ^ 2 / 2 +
    x * (m₃ / 3) ^ 3 * σ ^ 4 / 3

/-- Normalization makes the centered first moment vanish. -/
theorem centered_mean_eq_zero (s x : J → ℝ) (hs : ∑ j, s j = 1) :
    ∑ j, s j * (x j - mean s x) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  exact sub_self _

/-- The matched cubic coefficient cancels the central third moment. -/
theorem cubic_coefficient_eq_zero (s x : J → ℝ) (hs : ∑ j, s j = 1) :
    ∑ j, s j * (thirdMoment s x / 3 - (x j - mean s x) ^ 3 / 3) = 0 := by
  simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hs, one_mul]
  change thirdMoment s x / 3 - thirdMoment s x / 3 = 0
  ring

/-- Exact identity; every omitted term has degree at least five in sigma. -/
theorem tanhJet_substitution (y c σ : ℝ) :
    tanhJet (y * σ + c * σ ^ 3) =
      y * σ + (c - y ^ 3 / 3) * σ ^ 3 + σ ^ 5 * posteriorRemainder y c σ := by
  unfold tanhJet posteriorRemainder
  ring

/-- The posterior polynomial residual is exactly divisible by sigma to the fifth. -/
theorem posterior_jet_residual (s x : J → ℝ) (hs : ∑ j, s j = 1) (σ : ℝ) :
    (∑ j, s j * tanhJet (halfRootJet s x σ + σ * x j)) =
      σ ^ 5 * ∑ j, s j *
        posteriorRemainder (x j - mean s x) (thirdMoment s x / 3) σ := by
  have harg (j : J) : halfRootJet s x σ + σ * x j =
      (x j - mean s x) * σ + (thirdMoment s x / 3) * σ ^ 3 := by
    unfold halfRootJet
    ring
  simp_rw [harg, tanhJet_substitution, mul_add]
  simp only [Finset.sum_add_distrib]
  have hfirst : (∑ j, s j * ((x j - mean s x) * σ)) = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul, centered_mean_eq_zero s x hs, zero_mul]
  have hthird : (∑ j, s j *
      ((thirdMoment s x / 3 - (x j - mean s x) ^ 3 / 3) * σ ^ 3)) = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul, cubic_coefficient_eq_zero s x hs, zero_mul]
  rw [hfirst, hthird, zero_add, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact utility jet identity with the requested quadratic and quartic coefficients. -/
theorem utility_jet_expansion (m m₃ x σ : ℝ) :
    logCoshJet (-m * σ + m₃ / 3 * σ ^ 3) -
        logCoshJet (-m * σ + m₃ / 3 * σ ^ 3 + σ * x) =
      quadraticCoefficient m x * σ ^ 2 + quarticCoefficient m m₃ x * σ ^ 4 +
        σ ^ 6 * utilityRemainder m m₃ x σ := by
  unfold logCoshJet quadraticCoefficient quarticCoefficient utilityRemainder
  ring

/-- Full-menu moments instantiate the exact utility jet expansion. -/
theorem utility_jet_expansion_moments (s x : J → ℝ) (j : J) (σ : ℝ) :
    logCoshJet (halfRootJet s x σ) - logCoshJet (halfRootJet s x σ + σ * x j) =
      quadraticCoefficient (mean s x) (x j) * σ ^ 2 +
        quarticCoefficient (mean s x) (thirdMoment s x) (x j) * σ ^ 4 +
        σ ^ 6 * utilityRemainder (mean s x) (thirdMoment s x) (x j) σ :=
  utility_jet_expansion _ _ _ _

/-- Both displayed coefficients respect the outside-option normalization. -/
theorem outside_coefficients (m m₃ : ℝ) :
    quadraticCoefficient m 0 = 0 ∧ quarticCoefficient m m₃ 0 = 0 := by
  constructor <;> simp only [quadraticCoefficient, quarticCoefficient] <;> ring

/-- Conditional error transfer to a true scalar root. The caller must establish
both the lower secant bound and the error in replacing its posterior function
by the cubic tanh jet. No differentiability or Taylor bound is assumed silently. -/
theorem posterior_root_error (s x : J → ℝ) (hs : ∑ j, s j = 1)
    (σ : ℝ) (F : ℝ → ℝ) (a k E : ℝ) (hk : 0 < k) (hroot : F a = 0)
    (hsecant : k * |halfRootJet s x σ - a| ≤ |F (halfRootJet s x σ) - F a|)
    (happrox : |F (halfRootJet s x σ) -
      (∑ j, s j * tanhJet (halfRootJet s x σ + σ * x j))| ≤ E) :
    |halfRootJet s x σ - a| ≤
      (|σ ^ 5 * ∑ j, s j *
        posteriorRemainder (x j - mean s x) (thirdMoment s x / 3) σ| + E) / k := by
  rw [posterior_jet_residual s x hs σ] at happrox
  rw [hroot, sub_zero] at hsecant
  apply (le_div_iff₀ hk).mpr
  have htri := abs_add_le
    (F (halfRootJet s x σ) - σ ^ 5 * ∑ j, s j *
      posteriorRemainder (x j - mean s x) (thirdMoment s x / 3) σ)
    (σ ^ 5 * ∑ j, s j *
      posteriorRemainder (x j - mean s x) (thirdMoment s x / 3) σ)
  rw [sub_add_cancel] at htri
  nlinarith

/-- A binary menu with inside share one quarter has a nonzero quartic correction. -/
theorem binary_quarter_coefficients :
    quadraticCoefficient (1 / 4) 1 = -(1 / 4) ∧
      quarticCoefficient (1 / 4) (3 / 32) 1 = -(1 / 192) := by
  norm_num [quadraticCoefficient, quarticCoefficient]

/-- The binary-menu third moment used in the coefficient certificate. -/
theorem binary_quarter_moments :
    mean (fun b : Bool ↦ if b then 1 / 4 else 3 / 4)
      (fun b : Bool ↦ if b then 1 else 0) = 1 / 4 ∧
    thirdMoment (fun b : Bool ↦ if b then 1 / 4 else 3 / 4)
      (fun b : Bool ↦ if b then 1 else 0) = 3 / 32 := by
  norm_num [mean, thirdMoment, Fintype.sum_bool]

/-- Actual purchase probability with outside utility normalized to zero. -/
noncomputable def binaryPurchaseProbability (z : ℝ) : ℝ :=
  Real.exp z / (1 + Real.exp z)

/-- Actual demand from equally weighted tastes with shifts plus and minus sigma. -/
noncomputable def binaryMixedShare (δ σ : ℝ) : ℝ :=
  (binaryPurchaseProbability (δ + σ) + binaryPurchaseProbability (δ - σ)) / 2

/-- Fourth-order utility at the observed inside share one quarter and characteristic one. -/
noncomputable def binaryFourthOrderUtility (σ : ℝ) : ℝ :=
  Real.log (1 / 3) + quadraticCoefficient (1 / 4) 1 * σ ^ 2 +
    quarticCoefficient (1 / 4) (3 / 32) 1 * σ ^ 4

/-- The polynomial uses precisely the certified structural coefficients. -/
theorem binaryFourthOrderUtility_eq (σ : ℝ) :
    binaryFourthOrderUtility σ = Real.log (1 / 3) - σ ^ 2 / 4 - σ ^ 4 / 192 := by
  unfold binaryFourthOrderUtility
  rw [binary_quarter_coefficients.1, binary_quarter_coefficients.2]
  ring

/-- A utility below the log odds of one quarter gives a strictly smaller share. -/
theorem binaryPurchaseProbability_lt_quarter (z : ℝ) (hz : z < Real.log (1 / 3)) :
    binaryPurchaseProbability z < 1 / 4 := by
  have he : Real.exp z < 1 / 3 := by
    calc
      Real.exp z < Real.exp (Real.log (1 / 3)) := Real.exp_lt_exp.mpr hz
      _ = 1 / 3 := Real.exp_log (by norm_num)
  unfold binaryPurchaseProbability
  apply (div_lt_iff₀ (by linarith [Real.exp_pos z])).mpr
  linarith

/-- At sigma four even the high-taste utility lies below the target homogeneous log odds. -/
theorem binaryFourthOrderUtility_four_high :
    binaryFourthOrderUtility 4 + 4 = Real.log (1 / 3) - 4 / 3 := by
  rw [binaryFourthOrderUtility_eq]
  ring

/-- Actual mixed-logit demand at the fourth-order utility fails to reproduce the observed share. -/
theorem binary_fourth_order_actual_share_lt :
    binaryMixedShare (binaryFourthOrderUtility 4) 4 < 1 / 4 := by
  have hhigh : binaryFourthOrderUtility 4 + 4 < Real.log (1 / 3) := by
    rw [binaryFourthOrderUtility_four_high]
    linarith
  have hlow : binaryFourthOrderUtility 4 - 4 < Real.log (1 / 3) := by
    linarith
  have hp := binaryPurchaseProbability_lt_quarter _ hhigh
  have hm := binaryPurchaseProbability_lt_quarter _ hlow
  unfold binaryMixedShare
  linarith

/-- The structural fourth-order polynomial is not an exact inverse on all nonnegative sigmas. -/
theorem binary_fourth_order_not_global_exact :
    ¬ ∀ σ : ℝ, 0 ≤ σ → binaryMixedShare (binaryFourthOrderUtility σ) σ = 1 / 4 := by
  intro h
  exact (ne_of_lt binary_fourth_order_actual_share_lt) (h 4 (by norm_num))

end MathEconLib.Examples.Econometrics.MixedLogitExpansion
