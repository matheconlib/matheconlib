/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitScore
public import MathEconLibExamples.Econometrics.QuadraticGMM
import Mathlib.Data.Fintype.BigOperators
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

The final GMM result obtains the survey numerator derivatives from the logit
formula and allows weights linking the survey and market residuals. It takes
utility and taste derivatives and the linearized pricing system as inputs.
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

/-- A numerator derivative gives the objective derivative with fixed denominators.
This identity uses totalized division, including at zero denominators. Positive
conditioning masses are needed for the economic ratio interpretation. -/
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

open MixedLogitScore

variable {K : Type*} [Fintype K]

/-- Differentiate half the fixed-weight quadratic loss for the stacked market
and survey residuals. The left block contains the market residuals. The right
block contains predicted survey ratios minus their targets. All products in
this application are inside choices in one finite menu.

The numerator derivatives are obtained from mean utility and taste paths.
The weights `v` are evaluated at `t` using the entire residual vector. In
particular, off-diagonal weights may couple demand, pricing and survey errors.
The market derivative and linearized pricing equation are inputs. The demand
linearization follows from exact share matching.

Here `u r = v (Sum.inr r) / (D r).val` uses prediction minus target and the
half-quadratic criterion. For target-minus-prediction residuals `g`, symmetric
weight `W`, and criterion `N * gᵀ W g`, the numerator coefficient is
`-2 * N * (W *ᵥ g) (Sum.inr r) / (D r).val`.

To convert the whole criterion, let `S` be diagonal with `+1` on market rows
and `-1` on survey rows. If `g` and `W` use the companion's convention, set
`m = S *ᵥ g` and `H = S * W * S`. Then `mᵀ H m = gᵀ W g`, so multiplying
the half-quadratic criterion `mᵀ H m / 2` by `2 * N` gives the companion's
criterion. Conjugating the weight also changes market–survey cross weights. -/
theorem hasDerivAt_joint_GMM [DecidableEq J]
    (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ) (t : ℝ)
    (w : I → ℝ) (base : R → I → ℝ) (mask : R → J → ℝ) (s : J → ℝ)
    (reward : R → I → J → ℝ) (target : R → ℝ) (D : R → {d : ℝ // 0 < d})
    (W : Matrix (K ⊕ R) (K ⊕ R) ℝ) (m : (K ⊕ R) → ℝ → ℝ)
    (M B : Matrix J J ℝ) (dμ : I → J → ℝ)
    (dδ dc e gδ gc lam z : J → ℝ) (direct : ℝ)
    (hδ : ∀ j, HasDerivAt (fun x => δ x j) (dδ j) t)
    (hμ : ∀ i j, HasDerivAt (fun x => μ x i j) (dμ i j) t)
    (hD : ∀ r, (∑ i, w i * base r i) + ∑ j, mask r j * s j = (D r).val)
    (hm : ∀ k, DifferentiableAt ℝ (m k) t)
    (hsupply : M *ᵥ dc = B *ᵥ dδ + e)
    (hcost : Mᵀ *ᵥ lam = gc) :
    let p := fun x => purchase (δ x) (μ x)
    let H := fun j => payoffGradient w (p t) (fun _ k => if k = j then 1 else 0)
    let A : Matrix J J ℝ := Matrix.of fun j k => ∑ i, H j i k
    let b := fun j => ∑ i, H j i ⬝ᵥ dμ i
    let v := fun k => ((W + Wᵀ) *ᵥ (fun j => m j t)) k / 2
    let u := fun r => v (Sum.inr r) / (D r).val
    let G := fun r => payoffGradient w (p t) (reward r)
    let a := fun r => ∑ i, G r i ⬝ᵥ dμ i
    let C : Matrix R J ℝ := Matrix.of fun r j => ∑ i, G r i j
    (∀ᶠ x in 𝓝 t, ∀ j, ∑ i, w i * p x i j = s j) →
    (∀ᶠ x in 𝓝 t, ∀ r, m (Sum.inr r) x =
      (∑ i, w i * (p x i ⬝ᵥ reward r i)) / surveyMass w (base r) (mask r) (p x) -
        target r) →
    HasDerivAt (fun x => ∑ k, v (Sum.inl k) * m (Sum.inl k) x)
      (direct + gδ ⬝ᵥ dδ + gc ⬝ᵥ dc) t →
    Aᵀ *ᵥ z = (gδ + Cᵀ *ᵥ u) + Bᵀ *ᵥ lam →
    HasDerivAt (fun x => ((fun k => m k x) ⬝ᵥ (W *ᵥ (fun k => m k x))) / 2)
      (direct + u ⬝ᵥ a + lam ⬝ᵥ e - z ⬝ᵥ b) t := by
  intro p H A b v u G a C hshare hres hmarket hutility
  have hdemand : A *ᵥ dδ = -b :=
    linearized_share_equation δ μ t dδ dμ w s hδ hμ hshare
  let N := fun r x => ∑ i, w i * (p x i ⬝ᵥ reward r i)
  let vr := fun r => v (Sum.inr r)
  have hN (r : R) : HasDerivAt (N r) (a r + (C *ᵥ dδ) r) t :=
    hasDerivAt_surveyNumerator δ μ t dδ dμ w (reward r) hδ hμ
  have h := hasDerivAt_inverted_survey_objective w base mask s p N _ t
    A M B C dδ dc b e gδ gc lam z a vr (fun r => (D r).val) direct
    hshare hD hN hmarket hdemand hsupply hcost hutility
  apply QuadraticGMM.hasDerivAt_quadratic_of_scalarization W m t _ hm
  apply (h.sub_const (∑ r, vr r * target r)).congr_of_eventuallyEq
  apply hres.mono
  intro x hx
  change (∑ k, v k * m k x) = _
  rw [Fintype.sum_sum_type]
  simp only [hx, mul_sub, Finset.sum_sub_distrib, N, vr, add_sub_assoc]

end MathEconLib.Examples.Econometrics.PetrinSurveyAdjoint
