/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance
public import MathEconLib.ForMathlib.Order.LikelihoodRatio
import Mathlib.Tactic.Linarith

/-!
# Likelihood-ratio order and stochastic dominance for densities

Let `μ` be a reference measure on a measurable linearly ordered type, and let `p q` be integrable
real weights with `LikelihoodRatioLEOn p q`. On every measurable upper set `s`, the weighted masses
satisfy `(∫ₛ p) (∫ q) ≤ (∫ₛ q) (∫ p)`. For `x ∉ s` and `y ∈ s`, the upper-set property gives
`x ≤ y`, so `q x * p y ≤ q y * p x`. Integrating over `sᶜ` and then over `s` and splitting the
total integrals with `integral_add_compl` gives the comparison. No sign, normalization or
σ-finiteness hypothesis is needed.

For nonnegative densities with total mass one, the comparison becomes first-order stochastic
dominance of the probability measures `μ.withDensity (ENNReal.ofReal ∘ p)` and
`μ.withDensity (ENNReal.ofReal ∘ q)`. The tail, CDF and expected-utility results for `StochasticLE`
then apply.

The relation is a pointwise condition on the chosen density representatives `p` and `q`. Different
representatives of the same laws can satisfy or fail it.

## Main statements

* `LikelihoodRatioLEOn.setIntegral_mul_integral_le`: The upper-set comparison for integrable
  signed weights.
* `MathEconLib.isProbabilityMeasure_withDensity_ofReal`: A nonnegative density with integral one
  defines a probability measure.
* `LikelihoodRatioLEOn.stochasticLE_withDensity`: Likelihood-ratio order of normalized densities
  gives first-order stochastic dominance of the induced laws.

## References

* L. Dümbgen and A. Mösching, *On Stochastic Orders and Total Positivity* (2022), Theorem 1 and
  Remark 4. <https://arxiv.org/abs/2209.07868>
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders* (2007), Theorem 1.C.1.
  <https://doi.org/10.1007/978-0-387-34675-5>

## Tags

likelihood ratio order, stochastic dominance, density, upper set
-/

@[expose] public section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] [LinearOrder α] {μ : Measure α} {p q : α → ℝ}

/-- **Upper-set comparison under the likelihood-ratio order.** For integrable real weights with
`p ≤lr q` and a measurable upper set `s`, `(∫ₛ p) (∫ q) ≤ (∫ₛ q) (∫ p)`. The weights may take
either sign, and the reference measure is arbitrary. -/
theorem LikelihoodRatioLEOn.setIntegral_mul_integral_le (hlr : LikelihoodRatioLEOn p q)
    (hpi : Integrable p μ) (hqi : Integrable q μ) {s : Set α} (hs : MeasurableSet s)
    (hup : IsUpperSet s) :
    (∫ x in s, p x ∂μ) * (∫ x, q x ∂μ) ≤ (∫ x in s, q x ∂μ) * (∫ x, p x ∂μ) := by
  -- Every point outside an upper set lies below every point inside it.
  have hsep : ∀ x ∈ sᶜ, ∀ y ∈ s, q x * p y ≤ q y * p x := fun x hx y hy =>
    hlr (le_of_not_ge fun hyx => hx (hup hyx hy))
  -- Integrate over the complement at a fixed point of `s`.
  have hinner : ∀ y ∈ s, (∫ x in sᶜ, q x ∂μ) * p y ≤ q y * ∫ x in sᶜ, p x ∂μ := by
    intro y hy
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_mono_on (hqi.integrableOn.mul_const _) (hpi.integrableOn.const_mul _)
      hs.compl fun x hx => hsep x hx y hy
  -- Integrate the result over `s`.
  have houter : (∫ x in sᶜ, q x ∂μ) * (∫ x in s, p x ∂μ) ≤
      (∫ x in s, q x ∂μ) * ∫ x in sᶜ, p x ∂μ := by
    rw [← integral_const_mul, ← integral_mul_const]
    exact setIntegral_mono_on (hpi.integrableOn.const_mul _) (hqi.integrableOn.mul_const _) hs
      hinner
  rw [← integral_add_compl hs hpi, ← integral_add_compl hs hqi]
  nlinarith [houter]

namespace MathEconLib

-- The measure-level facts below need no order on α.
omit [LinearOrder α] in
/-- A nonnegative integrable density with integral one defines a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal (hp0 : 0 ≤ᵐ[μ] p) (hpi : Integrable p μ)
    (hp1 : ∫ x, p x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (p x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hpi hp0, hp1, ENNReal.ofReal_one]

omit [LinearOrder α] in
/-- The mass of a measurable set under a nonnegative integrable density is the real integral of the
density over the set. -/
private theorem withDensity_ofReal_apply (hp0 : 0 ≤ᵐ[μ] p) (hpi : Integrable p μ) {s : Set α}
    (hs : MeasurableSet s) :
    (μ.withDensity fun x => ENNReal.ofReal (p x)) s = ENNReal.ofReal (∫ x in s, p x ∂μ) := by
  rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hpi.integrableOn
    (ae_restrict_of_ae hp0)]

end MathEconLib

/-- **Likelihood-ratio order implies stochastic dominance for densities.** If `p ≤lr q` are
nonnegative densities with integral one against `μ`, the law with density `q` stochastically
dominates the law with density `p`: every measurable upper set has at least as much mass under
`μ.withDensity (ENNReal.ofReal ∘ q)`. -/
theorem LikelihoodRatioLEOn.stochasticLE_withDensity (hlr : LikelihoodRatioLEOn p q)
    (hp0 : 0 ≤ᵐ[μ] p) (hq0 : 0 ≤ᵐ[μ] q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    MathEconLib.StochasticLE (μ.withDensity fun x => ENNReal.ofReal (p x))
      (μ.withDensity fun x => ENNReal.ofReal (q x)) := by
  intro s hs hup
  rw [MathEconLib.withDensity_ofReal_apply hp0 hpi hs,
    MathEconLib.withDensity_ofReal_apply hq0 hqi hs]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [hp1, hq1, mul_one] using hlr.setIntegral_mul_integral_le hpi hqi hs hup
