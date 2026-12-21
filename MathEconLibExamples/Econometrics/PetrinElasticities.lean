/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.PetrinSurveyAdjoint
import Mathlib.Tactic.Ring

/-!
# Elasticity and markup derivatives

The application holds observed prices, shares and integration weights fixed.
It assumes a smooth path. Transporting a given covariance through the derivative
is a finite algebra identity. It makes no claim about sampling coverage.

The application follows the [PyBLP finite-draw specification](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html)
inspired by Amil Petrin (2002), [Quantifying the Benefits of New Products: The Case of the Minivan](https://doi.org/10.1086/340779),
*Journal of Political Economy* 110(4), 705–729. The results here cover the
calculus for that specification. Welfare counterfactuals are outside the scope.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.PetrinElasticities
open Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I]

/-- Own-price elasticity along a smooth parameter path, evaluated at fixed
observed price and share. Positive shares are needed for its economic meaning;
the displayed calculus identity also follows under Lean's totalized division. -/
theorem own_price_elasticity_derivative
    (w : I → ℝ) (a q : ℝ → I → ℝ) (da dq : I → ℝ)
    (price share t : ℝ)
    (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) t)
    (hq : ∀ i, HasDerivAt (fun x => q x i) (dq i) t) :
    HasDerivAt (fun x => -(price / share) * ∑ i, w i * a x i * q x i * (1 - q x i))
      (-(price / share) * ∑ i, w i *
        (da i * q t i * (1 - q t i) + a t i * (1 - 2 * q t i) * dq i)) t := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  convert (((ha i).const_mul (w i)).mul (hq i)).mul ((hq i).const_sub 1) using 1
  simp only [Pi.mul_apply]
  ring

/-- At fixed observed price, the markup derivative is minus the cost derivative. -/
theorem markup_derivative (c : ℝ → ℝ) (dc price t : ℝ)
    (hc : HasDerivAt c dc t) :
    HasDerivAt (fun x => price - c x) (-dc) t := by
  exact hc.const_sub price

/-- The price-normalized margin holds the observed price fixed. A positive
price is needed for its economic interpretation. -/
theorem margin_derivative (c : ℝ → ℝ) (dc price t : ℝ)
    (hc : HasDerivAt c dc t) :
    HasDerivAt (fun x => (price - c x) / price) (-dc / price) t := by
  exact (hc.const_sub price).div_const price

variable {K R : Type*} [Fintype K] [Fintype R]
/-- Delta-method covariance transport as a finite scalar identity. L maps
moment scores to parameter perturbations and D is the functional gradient.
Any probabilistic justification for treating S as a covariance is separate. -/
theorem scalar_variance_transport (L : Matrix K R ℝ) (S : Matrix R R ℝ)
    (D : K → ℝ) :
    D ⬝ᵥ ((L * S * Lᵀ) *ᵥ D) =
      (Lᵀ *ᵥ D) ⬝ᵥ (S *ᵥ (Lᵀ *ᵥ D)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

end MathEconLib.Examples.Econometrics.PetrinElasticities
