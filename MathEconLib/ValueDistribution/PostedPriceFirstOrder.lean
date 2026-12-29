/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLib.ValueDistribution.PostedPrice
public import MathEconLib.ValueDistribution.VirtualValue

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-Order Conditions for Posted Prices

This file differentiates posted-price seller profit and derives the necessary
first-order condition for an interior locally optimal price.

Under atomlessness, the CDF derivative is assumed only at the candidate price.
The primary conclusion is that division-free net virtual surplus is zero at an
interior local optimum. When the pointwise density is nonzero, this yields the
familiar equation `D.virtualValue density price = continuationValue`; for the
last buyer, whose continuation value is zero, it yields
`D.virtualValue density price = 0`.

No global density representative, bounded-support assumption, or
absolute-continuity assumption is required.
-/

namespace MathEconLib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open SingleParameterProblem

namespace ValueDistribution

/-- The derivative of posted-price seller profit is the negative of net
virtual surplus at the candidate price.

Here `density price` is the pointwise derivative of the CDF at `price`. The
function `density` need not be a global Radon--Nikodym density representative.
Atomlessness identifies the closed-tail posted-price demand with one minus the
CDF at every price.
The unconditional acquisition cost is constant in price and therefore does
not enter the derivative. -/
theorem hasDerivAt_sellerProfit_postedPriceProblem
    (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)]
    (lowestType highestType : ℝ) (density : ℝ → ℝ)
    (continuationValue acquisitionCost price : ℝ)
    (hcdf : HasDerivAt (cdf (D : Measure ℝ)) (density price) price) :
    HasDerivAt
      (fun candidatePrice ↦
        D.sellerProfit
          (postedPriceProblem lowestType highestType candidatePrice)
          continuationValue acquisitionCost)
      (-(D.virtualSurplusWeight density price -
          continuationValue * density price))
      price := by
  convert
    (((hasDerivAt_id price).sub_const continuationValue).mul
      ((hasDerivAt_const price 1).sub hcdf)).const_add
        (continuationValue - acquisitionCost) using 1
  · funext candidatePrice
    rw [D.sellerProfit_postedPriceProblem,
      D.probAtLeast_eq_one_sub_cdf]
    rfl
  · rw [D.virtualSurplusWeight_eq_sub_one_sub_cdf]
    simp only [Pi.sub_apply, id_eq]
    ring

/-- An interior locally optimal posted price has zero net virtual-surplus
weight.

This is a necessary condition. It does not assert that a price satisfying the
condition is globally or locally optimal. -/
theorem netVirtualSurplus_eq_zero_of_isLocalMaxOn_sellerProfit_postedPriceProblem
    (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)]
    (lowestType highestType : ℝ) (density : ℝ → ℝ)
    (continuationValue acquisitionCost price : ℝ)
    (hprice : price ∈ Ioo lowestType highestType)
    (hcdf : HasDerivAt (cdf (D : Measure ℝ)) (density price) price)
    (hmax :
      IsLocalMaxOn
        (fun candidatePrice ↦
          D.sellerProfit
            (postedPriceProblem lowestType highestType candidatePrice)
            continuationValue acquisitionCost)
        (Icc lowestType highestType) price) :
    D.virtualSurplusWeight density price -
      continuationValue * density price = 0 := by
  have hlocalMax :
      IsLocalMax
        (fun candidatePrice ↦
          D.sellerProfit
            (postedPriceProblem lowestType highestType candidatePrice)
            continuationValue acquisitionCost)
        price :=
    hmax.isLocalMax (Icc_mem_nhds hprice.1 hprice.2)
  have hderivativeZero :
      -(D.virtualSurplusWeight density price -
          continuationValue * density price) = 0 :=
    hlocalMax.hasDerivAt_eq_zero
      (D.hasDerivAt_sellerProfit_postedPriceProblem
        lowestType highestType density continuationValue acquisitionCost price
        hcdf)
  exact neg_eq_zero.mp hderivativeZero

/-- At an interior locally optimal posted price with nonzero density, virtual
value equals the seller's continuation value. -/
theorem virtualValue_eq_continuationValue_of_isLocalMaxOn_sellerProfit_postedPriceProblem
    (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)]
    (lowestType highestType : ℝ) (density : ℝ → ℝ)
    (continuationValue acquisitionCost price : ℝ)
    (hprice : price ∈ Ioo lowestType highestType)
    (hcdf : HasDerivAt (cdf (D : Measure ℝ)) (density price) price)
    (hmax :
      IsLocalMaxOn
        (fun candidatePrice ↦
          D.sellerProfit
            (postedPriceProblem lowestType highestType candidatePrice)
            continuationValue acquisitionCost)
        (Icc lowestType highestType) price)
    (hdensity : density price ≠ 0) :
    D.virtualValue density price = continuationValue := by
  have hnet :=
    D.netVirtualSurplus_eq_zero_of_isLocalMaxOn_sellerProfit_postedPriceProblem
      lowestType highestType density continuationValue acquisitionCost price
      hprice hcdf hmax
  apply mul_left_cancel₀ hdensity
  rw [← D.virtualSurplusWeight_eq_density_mul_virtualValue
    density price hdensity, sub_eq_zero.mp hnet]
  exact mul_comm continuationValue (density price)

/-- With zero continuation value, an interior locally optimal posted price
has virtual value zero whenever the density there is nonzero. -/
theorem virtualValue_eq_zero_of_isLocalMaxOn_sellerProfit_postedPriceProblem
    (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)]
    (lowestType highestType : ℝ) (density : ℝ → ℝ)
    (acquisitionCost price : ℝ)
    (hprice : price ∈ Ioo lowestType highestType)
    (hcdf : HasDerivAt (cdf (D : Measure ℝ)) (density price) price)
    (hmax :
      IsLocalMaxOn
        (fun candidatePrice ↦
          D.sellerProfit
            (postedPriceProblem lowestType highestType candidatePrice)
            0 acquisitionCost)
        (Icc lowestType highestType) price)
    (hdensity : density price ≠ 0) :
    D.virtualValue density price = 0 := by
  simpa using
    (D.virtualValue_eq_continuationValue_of_isLocalMaxOn_sellerProfit_postedPriceProblem
      lowestType highestType density 0 acquisitionCost price hprice hcdf hmax
      hdensity)

/-- Interleaved monotone functions have the same first-order approximations.
At each nearby point, take the lower bound from the left and the upper
bound from the right. The bounds are continuous even if the functions jump. -/
private theorem hasDerivAt_of_interleaved {f g : ℝ → ℝ} {x d : ℝ}
    (hfg : ∀ a b, a < b → f a ≤ g b) (hgf : ∀ a b, a < b → g a ≤ f b)
    (hf : HasDerivAt f d x) : HasDerivAt g d x := by
  have hx : g x = f x := by
    apply le_antisymm
    · apply ge_of_tendsto (hf.continuousAt.continuousWithinAt (s := Ioi x))
      exact eventually_mem_nhdsWithin.mono fun y hy ↦ hgf x y hy
    · apply le_of_tendsto (hf.continuousAt.continuousWithinAt (s := Iio x))
      exact eventually_mem_nhdsWithin.mono fun y hy ↦ hfg y x hy
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have h := hf.isLittleO.bound hε
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_le, hx] at h ⊢
  filter_upwards [h.eventually_nhds] with y hy
  let lo := fun z : ℝ ↦ f x + (z - x) * d - ε * |z - x|
  let hi := fun z : ℝ ↦ f x + (z - x) * d + ε * |z - x|
  have hlo : lo y ≤ g y := by
    have hc : Continuous lo := by unfold lo; fun_prop
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y))
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzy
    exact le_trans (by unfold lo; linarith [hz.1]) (hfg z y hzy)
  have hhi : g y ≤ hi y := by
    have hc : Continuous hi := by unfold hi; fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi y) (x := y))
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hyz
    exact le_trans (hgf y z hyz) (by unfold hi; linarith [hz.2])
  unfold lo at hlo
  unfold hi at hhi
  constructor <;> linarith

/-- Closed-tail demand has derivative `-d` exactly when the CDF has derivative
`d` at the same price. No atomlessness is required: the probabilities of
`Iio` and `Iic` interleave, even if atoms accumulate at the price. -/
theorem hasDerivAt_probAtLeast_iff_hasDerivAt_cdf
    (D : ValueDistribution) (price d : ℝ) :
    HasDerivAt D.probAtLeast (-d) price ↔
      HasDerivAt (cdf (D : Measure ℝ)) d price := by
  let F := fun x ↦ (D : Measure ℝ).real (Iio x)
  have hF : F = fun x ↦ 1 - D.probAtLeast x := by
    funext x
    rw [D.probAtLeast_eq_one_sub_measure_Iio, sub_sub_cancel]
  have h₁ (a b : ℝ) (hab : a < b) : F a ≤ cdf (D : Measure ℝ) b := by
    rw [cdf_eq_real]
    exact measureReal_mono (fun _ h ↦ (lt_trans h hab).le)
  have h₂ (a b : ℝ) (hab : a < b) : cdf (D : Measure ℝ) a ≤ F b := by
    rw [cdf_eq_real]
    exact measureReal_mono (Iic_subset_Iio.mpr hab)
  constructor
  · intro h
    apply hasDerivAt_of_interleaved h₁ h₂
    rw [hF]
    simpa using h.const_sub 1
  · intro h
    have h' := hasDerivAt_of_interleaved h₂ h₁ h
    rw [hF] at h'
    simpa using h'.const_sub 1

/-- At a point of CDF differentiability the derivative of posted-price profit
is minus net virtual surplus, even for a law with atoms elsewhere. Only the
value of `density` at the price is used. -/
theorem hasDerivAt_sellerProfit_postedPriceProblem_of_hasDerivAt_cdf
    (D : ValueDistribution) (lowestType highestType : ℝ) (density : ℝ → ℝ)
    (continuationValue acquisitionCost price : ℝ)
    (hcdf : HasDerivAt (cdf (D : Measure ℝ)) (density price) price) :
    HasDerivAt
      (fun candidatePrice ↦
        D.sellerProfit
          (postedPriceProblem lowestType highestType candidatePrice)
          continuationValue acquisitionCost)
      (-(D.virtualSurplusWeight density price -
          continuationValue * density price))
      price := by
  have hd := (D.hasDerivAt_probAtLeast_iff_hasDerivAt_cdf price _).mpr hcdf
  convert (((hasDerivAt_id price).sub_const continuationValue).mul hd).const_add
    (continuationValue - acquisitionCost) using 1
  · funext candidatePrice
    rw [D.sellerProfit_postedPriceProblem]
    rfl
  · simp only [virtualSurplusWeight, id_eq]
    ring

end ValueDistribution

end

end MathEconLib
