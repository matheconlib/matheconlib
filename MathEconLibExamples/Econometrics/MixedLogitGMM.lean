/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit
import MathEconLibExamples.Econometrics.CriterionError
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-logit inversion and two-step sample GMM

Each candidate parameter specifies type utilities in finitely many markets. Positive observed
shares have a unique inverse with outside utility zero. Inside recovered utilities, minus the
fitted structural index, enter instrument-weighted sample moments. Instrument weights may
include the sample normalization and may have either sign.

`twoStep_excess_criterion` connects uniform inversion accuracy to objective accuracy at both
estimation steps, allowing the second-step matrix to be recomputed from approximate first-step
residuals. The matrix error is an explicit input: the theorem does not assume that covariance
inversion is uniformly stable, or that a small first-step criterion gap implies parameter
accuracy. The weighting rule can be a covariance inverse when its numerical error is separately
certified. No positivity of the matrix is needed for these perturbation inequalities.

The conclusions concern finite-sample criterion gaps. Global approximate minimization is an
explicit premise; no population identification, consistency, standard-error validity, or
predictive improvement is asserted.

## References

Steven Berry, James Levinsohn and Ariel Pakes (1995), *Automobile Prices in Market Equilibrium*,
Econometrica 63, 841–890, [Section 5](https://pages.stern.nyu.edu/~wgreene/Econometrics/BLP.pdf).
This example uses demand inversion and IV moments. It omits the supply equations and adds
finite-sample bounds for numerical errors.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitGMM

open MeasureTheory MathEconLib.Probability
open MathEconLib.Choice.Stochastic.MixedLogit
open scoped BigOperators

variable {Θ M J T K R : Type*}

/-- An observed finite-market mixed-logit model. `none` is the outside option;
parameters affect type utilities, while observed shares remain fixed. -/
structure DemandModel (Θ M J T : Type*) [Fintype J] [MeasurableSpace T] where
  law : Measure T
  probability : IsProbabilityMeasure law
  tastes : Θ → M → T → Option J → ℝ
  measurable : ∀ θ m j, AEMeasurable (fun t => tastes θ m t j) law
  shares : M → FinDist (Option J)
  positive : ∀ m j, 0 < (shares m).pmf j

namespace DemandModel

variable [Fintype J] [MeasurableSpace T] (D : DemandModel Θ M J T)

/-- The public mixed-logit recovery theorem applies to every market and parameter. -/
theorem inverse_exists (θ : Θ) (m : M) :
    ∃! u, u none = 0 ∧ share D.law (D.tastes θ m) u = (D.shares m).pmf := by
  let := D.probability
  exact existsUnique_utility D.law (D.tastes θ m) (D.measurable θ m)
    none (D.shares m) (D.positive m)

/-- The unique normalized utility vector implied by the market's shares. -/
noncomputable def utility (θ : Θ) (m : M) : Option J → ℝ :=
  (inverse_exists D θ m).exists.choose

/-- Recovered utilities reproduce the observed shares and normalize the outside utility. -/
theorem utility_spec (θ : Θ) (m : M) :
    D.utility θ m none = 0 ∧
      share D.law (D.tastes θ m) (D.utility θ m) = (D.shares m).pmf :=
  (inverse_exists D θ m).exists.choose_spec

/-- Every normalized share-matching vector is the utility vector used by the moments. -/
theorem utility_unique (θ : Θ) (m : M) (u : Option J → ℝ)
    (hu : u none = 0 ∧ share D.law (D.tastes θ m) u = (D.shares m).pmf) :
    u = D.utility θ m :=
  (inverse_exists D θ m).unique hu (D.utility_spec θ m)

/-- Market-product rows omit the normalized outside option from the IV moments. -/
noncomputable def insideUtility (θ : Θ) (p : M × J) : ℝ := D.utility θ p.1 (some p.2)

end DemandModel

/-- An IV sample moment. Weights include instruments and any sample normalization. -/
noncomputable def moment [Fintype R] (z fitted utility : R → ℝ) : ℝ :=
  ∑ p, z p * (utility p - fitted p)

/-- A finite quadratic GMM criterion. -/
noncomputable def objective [Fintype K] (g : K → ℝ) (W : K → K → ℝ) : ℝ :=
  ∑ k, ∑ l, g k * W k l * g l

/-- Evaluate the GMM criterion after inverting demand and subtracting the fitted index. -/
noncomputable def criterion [Fintype R] [Fintype K] (z : K → R → ℝ)
    (fitted utility : Θ → R → ℝ) (W : K → K → ℝ) (θ : Θ) : ℝ :=
  objective (fun k => moment (z k) (fitted θ) (utility θ)) W

/-- Form a second-step matrix from first-step structural residuals. The rule may include
regularization. Its analytic and numerical accuracy is a separate premise below. -/
def weightAt (rule : (R → ℝ) → K → K → ℝ) (fitted utility : Θ → R → ℝ)
    (first : Θ) : K → K → ℝ := rule (fun p => utility first p - fitted first p)

/-- Utility error propagates through signed instruments by their absolute row sum. -/
theorem moment_error [Fintype R] (z fitted approximate exact : R → ℝ) (ε : ℝ)
    (h : ∀ p, |approximate p - exact p| ≤ ε) :
    |moment z fitted approximate - moment z fitted exact| ≤ (∑ p, |z p|) * ε := by
  unfold moment
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  exact mul_le_mul_of_nonneg_left (h p) (abs_nonneg _)

/-- Joint perturbation of both moments and the weighting matrix. -/
theorem objective_error [Fintype K] (g gt : K → ℝ) (W Wt : K → K → ℝ)
    (e B C d : ℝ) (he : 0 ≤ e) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hg : ∀ k, |g k| ≤ B) (hgt : ∀ k, |gt k| ≤ B)
    (hge : ∀ k, |gt k - g k| ≤ e)
    (hW : ∀ k l, |W k l| ≤ C) (hWd : ∀ k l, |Wt k l - W k l| ≤ d) :
    |objective gt Wt - objective g W| ≤
      (Fintype.card K : ℝ)^2 * (2 * e * B * C + B^2 * d) := by
  have hterm : ∀ k l, |gt k * Wt k l * gt l - g k * W k l * g l| ≤
      2 * e * B * C + B^2 * d := by
    intro k l
    have h1 : |(gt k - g k) * W k l * gt l| ≤ e * C * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hge k) (hW k l) (abs_nonneg _) he)
        (hgt l) (abs_nonneg _) (mul_nonneg he hC)
    have h2 : |g k * W k l * (gt l - g l)| ≤ B * C * e := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hg k) (hW k l) (abs_nonneg _) hB)
        (hge l) (abs_nonneg _) (mul_nonneg hB hC)
    have h3 : |gt k * (Wt k l - W k l) * gt l| ≤ B * d * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hgt k) (hWd k l) (abs_nonneg _) hB)
        (hgt l) (abs_nonneg _) (mul_nonneg hB hd)
    have hid : gt k * Wt k l * gt l - g k * W k l * g l =
        ((gt k - g k) * W k l * gt l + g k * W k l * (gt l - g l)) +
          gt k * (Wt k l - W k l) * gt l := by ring
    rw [hid]
    calc
      _ ≤ |(gt k - g k) * W k l * gt l + g k * W k l * (gt l - g l)| +
          |gt k * (Wt k l - W k l) * gt l| := abs_add_le _ _
      _ ≤ (|(gt k - g k) * W k l * gt l| + |g k * W k l * (gt l - g l)|) +
          |gt k * (Wt k l - W k l) * gt l| :=
            add_le_add
              (abs_add_le ((gt k - g k) * W k l * gt l) (g k * W k l * (gt l - g l)))
              (le_refl |gt k * (Wt k l - W k l) * gt l|)
      _ ≤ (e * C * B + B * C * e) + B * d * B := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  unfold objective
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |(∑ l, gt k * Wt k l * gt l) - ∑ l, g k * W k l * g l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : K, ∑ l : K, (2 * e * B * C + B^2 * d) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => hterm k l)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- A uniform numerical error in inversion and a separate matrix error bound control
criterion error. No curvature or parameter identification is needed. -/
theorem criterion_error [Fintype R] [Fintype K]
    (z : K → R → ℝ) (fitted approximate exact : Θ → R → ℝ)
    (W Wt : K → K → ℝ) (A ε B C d : ℝ) (θ : Θ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hz : ∀ k, (∑ p, |z k p|) ≤ A)
    (hu : ∀ p, |approximate θ p - exact θ p| ≤ ε)
    (hg : ∀ k, |moment (z k) (fitted θ) (exact θ)| ≤ B)
    (hgt : ∀ k, |moment (z k) (fitted θ) (approximate θ)| ≤ B)
    (hW : ∀ k l, |W k l| ≤ C) (hWd : ∀ k l, |Wt k l - W k l| ≤ d) :
    |criterion z fitted approximate Wt θ - criterion z fitted exact W θ| ≤
      (Fintype.card K : ℝ)^2 * (2 * (A*ε) * B * C + B^2 * d) := by
  apply objective_error _ _ W Wt (A*ε) B C d (mul_nonneg hA hε) hB hC hd hg hgt
  · intro k
    exact (moment_error (z k) (fitted θ) (approximate θ) (exact θ) ε hu).trans
      (mul_le_mul_of_nonneg_right (hz k) hε)
  · exact hW
  · exact hWd

private theorem criterion_gap (Q Qt : Θ → ℝ) (η τ : ℝ) (hat star : Θ)
    (hhat : |Qt hat - Q hat| ≤ η) (hstar : |Qt star - Q star| ≤ η)
    (hopt : Qt hat ≤ Qt star + τ) : Q hat ≤ Q star + τ + 2*η := by
  simpa only [two_mul, add_right_comm] using
    criterion_excess_le_of_two_point_error (Q := Q) (A := Qt)
      (abs_le.mp hhat).1 (abs_le.mp hstar).2 hopt

/-- The two-step estimation certificate. Both steps compare to any feasible reference;
choosing exact minimizers gives excess-criterion bounds. The exact second-step matrix is
formed at `first`, while the implemented matrix uses approximate residuals at `firstHat`.
`hWd` accounts jointly for this change of first-step parameter, inversion error, and numerical
formation of the matrix. It must be certified separately; the first inequality alone does
not imply it. The utilities in both exact criteria are the unique mixed-logit inverses. -/
theorem twoStep_excess_criterion [Fintype M] [Fintype J] [Fintype K] [MeasurableSpace T]
    (D : DemandModel Θ M J T) (feasible : Set Θ) (z : K → M × J → ℝ)
    (fitted approximate : Θ → M × J → ℝ) (W₁ : K → K → ℝ)
    (weightRule approximateWeightRule : (M × J → ℝ) → K → K → ℝ)
    (first firstHat star hat : Θ) (A ε B C₁ C₂ d τ₁ τ₂ : ℝ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd : 0 ≤ d)
    (hfirst : first ∈ feasible) (hfirstHat : firstHat ∈ feasible)
    (hstar : star ∈ feasible) (hhat : hat ∈ feasible)
    (hz : ∀ k, (∑ p, |z k p|) ≤ A)
    (hu : ∀ θ ∈ feasible, ∀ p, |approximate θ p - D.insideUtility θ p| ≤ ε)
    (hg : ∀ θ ∈ feasible, ∀ k, |moment (z k) (fitted θ) (D.insideUtility θ)| ≤ B)
    (hgt : ∀ θ ∈ feasible, ∀ k, |moment (z k) (fitted θ) (approximate θ)| ≤ B)
    (hW₁ : ∀ k l, |W₁ k l| ≤ C₁)
    (hW₂ : ∀ k l, |weightAt weightRule fitted D.insideUtility first k l| ≤ C₂)
    (hWd : ∀ k l,
      |weightAt approximateWeightRule fitted approximate firstHat k l -
        weightAt weightRule fitted D.insideUtility first k l| ≤ d)
    (hopt₁ : ∀ θ ∈ feasible,
      criterion z fitted approximate W₁ firstHat ≤ criterion z fitted approximate W₁ θ + τ₁)
    (hopt₂ : ∀ θ ∈ feasible,
      criterion z fitted approximate
          (weightAt approximateWeightRule fitted approximate firstHat) hat ≤
        criterion z fitted approximate
          (weightAt approximateWeightRule fitted approximate firstHat) θ + τ₂) :
    criterion z fitted D.insideUtility W₁ firstHat ≤
        criterion z fitted D.insideUtility W₁ first + τ₁ +
          2*((Fintype.card K : ℝ)^2 * (2*(A*ε)*B*C₁)) ∧
    criterion z fitted D.insideUtility (weightAt weightRule fitted D.insideUtility first) hat ≤
        criterion z fitted D.insideUtility (weightAt weightRule fitted D.insideUtility first) star +
          τ₂ + 2*((Fintype.card K : ℝ)^2 * (2*(A*ε)*B*C₂ + B^2*d)) := by
  have he₁ (θ : Θ) (hθ : θ ∈ feasible) := criterion_error z fitted approximate D.insideUtility
    W₁ W₁ A ε B C₁ 0 θ hA hε hB hC₁ (le_refl 0) hz (hu θ hθ) (hg θ hθ) (hgt θ hθ)
    hW₁ (fun _ _ => by simp)
  have he₂ (θ : Θ) (hθ : θ ∈ feasible) := criterion_error z fitted approximate D.insideUtility
    (weightAt weightRule fitted D.insideUtility first)
    (weightAt approximateWeightRule fitted approximate firstHat)
    A ε B C₂ d θ hA hε hB hC₂ hd hz (hu θ hθ) (hg θ hθ) (hgt θ hθ) hW₂ hWd
  constructor
  · simpa only [mul_zero, add_zero] using criterion_gap _ _ _ τ₁ firstHat first
      (he₁ firstHat hfirstHat) (he₁ first hfirst) (hopt₁ first hfirst)
  · exact criterion_gap _ _ _ τ₂ hat star (he₂ hat hhat) (he₂ star hstar) (hopt₂ star hstar)

end MathEconLib.Examples.Econometrics.MixedLogitGMM
