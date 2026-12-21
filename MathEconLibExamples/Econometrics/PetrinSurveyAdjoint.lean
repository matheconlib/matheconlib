/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitAutomobile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Petrin survey moments in a joint demand and supply gradient

Share inversion fixes the mass of buyers in each vehicle class, while the
composition of those buyers can change. In the ten first-choice ratios used in
Mirlind Mustafa's [Petrin example](https://github.com/matheconlib/matheconlib/pull/956),
eight denominators are class purchases and two are income-group masses including
nonbuyers. The class-purchase identity uses the same integration weights for the
survey prediction and the share equation.

`surveyMass_eq_observed` turns both kinds of denominators into constants.
`hasDerivAt_inverted_survey_objective` then differentiates a scalar combination
of the ratios along an exactly inverted path. It reuses the utility and cost
adjoints of `MixedLogitAutomobile.coupled_adjoint`. Each numerator can depend on
the parameters directly and through mean utilities.

The path derivatives and the linearized demand and supply equations are inputs.
The proof covers finite sums and real arithmetic. An application must establish
positive conditioning masses and check numerical accuracy separately.

## References

Amil Petrin (2002), *Quantifying the Benefits of New Products: The Case of the Minivan*,
Journal of Political Economy 110(4), 705–729.
[DOI: 10.1086/340779](https://doi.org/10.1086/340779).
The finite survey specification follows the
[PyBLP tutorial](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html).
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.PetrinSurveyAdjoint

open Matrix
open scoped Topology BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

/-- With zero base the mask selects a product class. With a zero mask the
base selects a household group, including households who buy nothing. -/
noncomputable def surveyMass (w base : I → ℝ) (mask : J → ℝ) (p : I → J → ℝ) : ℝ :=
  ∑ i, w i * (base i + ∑ j, mask j * p i j)

/-- Matching product shares fixes the denominator. Indices can include
the market, with probabilities set to zero outside each agent's market. -/
theorem surveyMass_eq_observed (w base : I → ℝ) (mask s : J → ℝ) (p : I → J → ℝ)
    (hshare : ∀ j, ∑ i, w i * p i j = s j) :
    surveyMass w base mask p = (∑ i, w i * base i) + ∑ j, mask j * s j := by
  simp only [surveyMass, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hshare j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Direct numerator partials and utility responses use rescaled survey weights. -/
theorem weighted_ratio_direction (C : Matrix R J ℝ) (a v D : R → ℝ)
    (dδ : J → ℝ) :
    (∑ r, v r * ((a r + (C *ᵥ dδ) r) / D r)) =
      (fun r => v r / D r) ⬝ᵥ a +
        (Cᵀ *ᵥ (fun r => v r / D r)) ⬝ᵥ dδ := by
  calc
    _ = (fun r => v r / D r) ⬝ᵥ (a + C *ᵥ dδ) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Pi.add_apply]
      ring
    _ = _ := by rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose]

/-- A numerator derivative gives the objective derivative with fixed denominators. -/
theorem survey_derivative (C : Matrix R J ℝ) (a v D : R → ℝ)
    (dδ : J → ℝ) (N : R → ℝ → ℝ) (t : ℝ)
    (hN : ∀ r, HasDerivAt (N r) (a r + (C *ᵥ dδ) r) t) :
    HasDerivAt (fun x => ∑ r, v r * (N r x / D r))
      ((fun r => v r / D r) ⬝ᵥ a +
        (Cᵀ *ᵥ (fun r => v r / D r)) ⬝ᵥ dδ) t := by
  rw [← weighted_ratio_direction]
  exact HasDerivAt.fun_sum fun r _ => ((hN r).div_const (D r)).const_mul (v r)

/-- Combine survey moments with the demand-supply adjoint in one utility adjoint equation.
`direct` and `a` retain base-objective and survey-numerator direct partials. -/
theorem survey_coupled_adjoint (A M B : Matrix J J ℝ) (C : Matrix R J ℝ)
    (dδ dc b e gδ gc lam z : J → ℝ) (a v D : R → ℝ) (direct : ℝ)
    (hdemand : A *ᵥ dδ = -b)
    (hsupply : M *ᵥ dc = B *ᵥ dδ + e)
    (hcost : Mᵀ *ᵥ lam = gc)
    (hutility : Aᵀ *ᵥ z =
      (gδ + Cᵀ *ᵥ (fun r => v r / D r)) + Bᵀ *ᵥ lam) :
    direct + gδ ⬝ᵥ dδ + gc ⬝ᵥ dc +
      (∑ r, v r * ((a r + (C *ᵥ dδ) r) / D r)) =
    direct + (fun r => v r / D r) ⬝ᵥ a + lam ⬝ᵥ e - z ⬝ᵥ b := by
  have h := MixedLogitAutomobile.coupled_adjoint
    A M B dδ dc b e (gδ + Cᵀ *ᵥ (fun r => v r / D r)) gc lam z
    hdemand hsupply hcost hutility
  rw [add_dotProduct] at h
  rw [weighted_ratio_direction]
  linarith

/-- A base objective plus a fixed linear combination of survey ratios.
The share restrictions hold in a neighborhood along the parameter path.
Positive conditioning masses are required to interpret ratios economically. -/
theorem hasDerivAt_inverted_survey_objective
    (w : I → ℝ) (base : R → I → ℝ) (mask : R → J → ℝ) (s : J → ℝ)
    (p : ℝ → I → J → ℝ) (N : R → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ)
    (A M B : Matrix J J ℝ) (C : Matrix R J ℝ)
    (dδ dc b e gδ gc lam z : J → ℝ) (a v D : R → ℝ) (direct : ℝ)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ j, ∑ i, w i * p x i j = s j)
    (hD : ∀ r, (∑ i, w i * base r i) + ∑ j, mask r j * s j = D r)
    (hN : ∀ r, HasDerivAt (N r) (a r + (C *ᵥ dδ) r) t)
    (hL : HasDerivAt L (direct + gδ ⬝ᵥ dδ + gc ⬝ᵥ dc) t)
    (hdemand : A *ᵥ dδ = -b)
    (hsupply : M *ᵥ dc = B *ᵥ dδ + e)
    (hcost : Mᵀ *ᵥ lam = gc)
    (hutility : Aᵀ *ᵥ z =
      (gδ + Cᵀ *ᵥ (fun r => v r / D r)) + Bᵀ *ᵥ lam) :
    HasDerivAt (fun x => L x + ∑ r, v r * (N r x / surveyMass w (base r) (mask r) (p x)))
      (direct + (fun r => v r / D r) ⬝ᵥ a + lam ⬝ᵥ e - z ⬝ᵥ b) t := by
  rw [← survey_coupled_adjoint A M B C dδ dc b e gδ gc lam z a v D direct
    hdemand hsupply hcost hutility, weighted_ratio_direction]
  apply (hL.fun_add (survey_derivative C a v D dδ N t hN)).congr_of_eventuallyEq
  apply hshare.mono
  intro x hx
  change L x + (∑ r, v r * (N r x / surveyMass w (base r) (mask r) (p x))) =
    L x + ∑ r, v r * (N r x / D r)
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [surveyMass_eq_observed w (base r) (mask r) s (p x) hx, hD r]

end MathEconLib.Examples.Econometrics.PetrinSurveyAdjoint
