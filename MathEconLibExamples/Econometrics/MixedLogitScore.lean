/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitAutomobile
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating a first-choice survey numerator

For a fixed payoff on purchases, the derivative with respect to a product's
utility is its probability times its payoff relative to the household's expected
payoff. The outside option has zero utility and zero payoff. A weighted sum of
these derivatives can be evaluated without constructing a product-by-product
Jacobian for every household.

The primitives are differentiable paths of mean utilities and taste shifts.
The aggregate formula separates the direct taste effect from the contribution
through mean utilities. It supplies the numerator derivative in
`PetrinSurveyAdjoint.hasDerivAt_inverted_survey_objective`.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitScore

open MixedLogitAutomobile Matrix
open scoped Topology

variable {I J : Type*} [Fintype J]

/-- Conditional purchase probabilities with a normalized outside option.
The scaled expression in `MixedLogitAutomobile.row_inside_eq` gives the same values. -/
noncomputable def purchase (δ : J → ℝ) (μ : I → J → ℝ) (i : I) (j : J) : ℝ :=
  Real.exp (δ j + μ i j) / denominator δ μ i

/-- The derivative of a conditional expected payoff, evaluated by centering
the payoff once. All inside and outside probabilities use one denominator. -/
theorem hasDerivAt_expectedPayoff (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ)
    (t : ℝ) (dδ : J → ℝ) (dμ : I → J → ℝ) (i : I) (r : J → ℝ)
    (hδ : ∀ j, HasDerivAt (fun x => δ x j) (dδ j) t)
    (hμ : ∀ j, HasDerivAt (fun x => μ x i j) (dμ i j) t) :
    HasDerivAt (fun x => purchase (δ x) (μ x) i ⬝ᵥ r)
      (∑ j, purchase (δ t) (μ t) i j * (r j - purchase (δ t) (μ t) i ⬝ᵥ r) *
        (dμ i j + dδ j)) t := by
  let a := fun (x : ℝ) j => Real.exp (δ x j + μ x i j)
  let da := fun j => a t j * (dδ j + dμ i j)
  let den := fun x => denominator (δ x) (μ x) i
  have hd : den t ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => (Real.exp_pos (δ t j + μ t i j)).le))
  have ha (j : J) : HasDerivAt (fun x => a x j) (da j) t :=
    ((hδ j).add (hμ j)).exp
  have hden : HasDerivAt den (∑ j, da j) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ha j).const_add 1
  have hnum : HasDerivAt (fun x => ∑ j, a x j * r j) (∑ j, da j * r j) t :=
    HasDerivAt.fun_sum fun j _ => (ha j).mul_const (r j)
  have heq (x : ℝ) : purchase (δ x) (μ x) i ⬝ᵥ r = (∑ j, a x j * r j) / den x := by
    simp only [dotProduct, purchase, div_mul_eq_mul_div, Finset.sum_div, a, den]
  simp_rw [heq]
  convert hnum.fun_div hden hd using 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a t j / den t * (r j - (∑ k, a t k * r k) / den t) * (dμ i j + dδ j) =
    (da j * r j * den t - (∑ k, a t k * r k) * da j) / den t ^ 2
  dsimp only [da]
  field_simp
  ring

/-- Weighted probability times the household's centered payoff. -/
noncomputable def payoffGradient (w : I → ℝ) (p r : I → J → ℝ) (i : I) (j : J) : ℝ :=
  w i * (p i j * (r i j - p i ⬝ᵥ r i))

/-- Contract any number of survey payoffs before differentiating. This is the
scalar optimization path. The separate rows remain available for inference. -/
theorem payoffGradient_sum {R : Type*} [Fintype R] (w : I → ℝ) (p : I → J → ℝ)
    (r : R → I → J → ℝ) (u : R → ℝ) (i : I) (j : J) :
    payoffGradient w p (fun h k => ∑ l, u l * r l h k) i j =
      ∑ l, u l * payoffGradient w p (r l) i j := by
  have center : (p i ⬝ᵥ fun k => ∑ l, u l * r l i k) =
      ∑ l, u l * (p i ⬝ᵥ r l i) := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  unfold payoffGradient
  rw [center, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

variable [Fintype I]

/-- Split the numerator derivative into a direct taste term and a row acting on
the mean-utility response. Integration weights and payoffs are fixed. -/
theorem hasDerivAt_surveyNumerator (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ)
    (t : ℝ) (dδ : J → ℝ) (dμ : I → J → ℝ) (w : I → ℝ) (r : I → J → ℝ)
    (hδ : ∀ j, HasDerivAt (fun x => δ x j) (dδ j) t)
    (hμ : ∀ i j, HasDerivAt (fun x => μ x i j) (dμ i j) t) :
    let G := payoffGradient w (purchase (δ t) (μ t)) r
    HasDerivAt (fun x => ∑ i, w i * (purchase (δ x) (μ x) i ⬝ᵥ r i))
      ((∑ i, G i ⬝ᵥ dμ i) + (fun j => ∑ i, G i j) ⬝ᵥ dδ) t := by
  intro G
  have part : (fun j => ∑ i, G i j) ⬝ᵥ dδ = ∑ i, G i ⬝ᵥ dδ := by
    simp only [dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [part, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_expectedPayoff δ μ t dδ dμ i (r i) hδ (hμ i)).const_mul (w i) using 1
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by dsimp only [G, payoffGradient]; ring

/-- The centered payoff for each product indicator gives a row of the share
Jacobian and its direct taste effect. Along a share-matching path these cancel.
This is the demand equation for the adjoint, without inverting a matrix. -/
theorem linearized_share_equation [DecidableEq J]
    (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ) (t : ℝ)
    (dδ : J → ℝ) (dμ : I → J → ℝ) (w : I → ℝ) (s : J → ℝ)
    (hδ : ∀ j, HasDerivAt (fun x => δ x j) (dδ j) t)
    (hμ : ∀ i j, HasDerivAt (fun x => μ x i j) (dμ i j) t)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ j, ∑ i, w i * purchase (δ x) (μ x) i j = s j) :
    let H := fun j => payoffGradient w (purchase (δ t) (μ t))
      (fun _ k => if k = j then 1 else 0)
    let A : Matrix J J ℝ := Matrix.of fun j k => ∑ i, H j i k
    let b := fun j => ∑ i, H j i ⬝ᵥ dμ i
    A *ᵥ dδ = -b := by
  intro H A b
  ext j
  let r := fun (_ : I) (k : J) => if k = j then (1 : ℝ) else 0
  have hd := hasDerivAt_surveyNumerator δ μ t dδ dμ w r hδ hμ
  have hc : HasDerivAt (fun x => ∑ i, w i * (purchase (δ x) (μ x) i ⬝ᵥ r i)) 0 t := by
    apply (hasDerivAt_const t (s j)).congr_of_eventuallyEq
    apply hshare.mono
    intro x hx
    simpa [r, dotProduct] using hx j
  have h : b j + (A *ᵥ dδ) j = 0 := hd.unique hc
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

end MathEconLib.Examples.Econometrics.MixedLogitScore
