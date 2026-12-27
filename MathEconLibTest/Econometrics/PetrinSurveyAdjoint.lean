/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.PetrinSurveyAdjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An inverted survey objective with direct and indirect effects

One household type buys the inside product with probability one half, so the
conditioning mass is one half along the entire path. The survey numerator has
direct derivative seven and utility contribution minus six. The base objective
has derivative minus five. Thus the combined derivative is minus three.

This exact example checks the adjoint calculation on synthetic inputs.
-/

open Matrix
open MathEconLib.Examples.Econometrics.PetrinSurveyAdjoint

/- The application flips survey entries only: σ is +1 on market entries and −1
on survey entries. Conjugation also converts cross weights; symmetry is unnecessary. -/
example {ι : Type*} [Fintype ι] (σ g : ι → ℝ) (W : Matrix ι ι ℝ)
    (hσ : ∀ i, σ i * σ i = 1) :
    let m := fun i => σ i * g i
    let H : Matrix ι ι ℝ := fun i j => σ i * W i j * σ j
    (∀ i, (H *ᵥ m) i = σ i * (W *ᵥ g) i) ∧ m ⬝ᵥ (H *ᵥ m) = g ⬝ᵥ (W *ᵥ g) := by
  intro m H
  have hmul (i) : (H *ᵥ m) i = σ i * (W *ᵥ g) i := by
    change (∑ j, (σ i * W i j * σ j) * (σ j * g j)) = σ i * ∑ j, W i j * g j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (σ j * σ j) * (σ i * (W i j * g j)) := by ring
      _ = _ := by rw [hσ, one_mul]
  refine ⟨hmul, ?_⟩
  change (∑ i, (σ i * g i) * (H *ᵥ m) i) = ∑ i, g i * (W *ᵥ g) i
  simp_rw [hmul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (σ i * σ i) * (g i * (W *ᵥ g) i) := by ring
    _ = _ := by rw [hσ, one_mul]

example (t : ℝ) : HasDerivAt (fun x : ℝ => -5 * x + x / (1 / 2)) (-3) t := by
  let mat (x : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => x
  let vec (x : ℝ) : Unit → ℝ := fun _ => x
  have h := hasDerivAt_inverted_survey_objective
    (vec 1) (fun _ => vec 0) (fun _ => vec 1) (vec (1 / 2))
    (fun _ _ _ => 1 / 2) (fun _ x => x) (fun x => -5 * x) t
    (mat 2) (mat 3) (mat 5) (mat 3)
    (vec (-2)) (vec (-1)) (vec 4) (vec 7) (vec 2) (vec 6) (vec 2) (vec 9)
    (vec 7) (vec 1) (vec (1 / 2)) 5
    (Filter.Eventually.of_forall (by intro x j; simp [vec]))
    (by intro r; norm_num [vec])
    (by
      intro r
      convert hasDerivAt_id' t using 1; norm_num [mat, vec, mulVec, dotProduct])
    (by
      convert (hasDerivAt_id' t).const_mul (-5 : ℝ) using 1;
        norm_num [vec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct, Function.swap])
    (by ext; norm_num [mat, vec, mulVec, dotProduct, Function.swap])
  norm_num [vec, surveyMass, dotProduct] at h ⊢
  exact h

/-!
Two equally weighted household types can change their composition while fixing
the aggregate share. For parameters between zero and one, these are probabilities.
-/
example (t : ℝ) :
    surveyMass (fun _ : Bool => (1 : ℝ) / 2) (fun _ => 0)
      (fun _ : Unit => 1) (fun i _ => if i then t else 1 - t) = 1 / 2 := by
  have h := surveyMass_eq_observed (fun _ : Bool => (1 : ℝ) / 2) (fun _ => 0)
    (fun _ : Unit => 1) (fun _ => 1 / 2) (fun i _ => if i then t else 1 - t)
    (by intro j; simp; ring)
  simpa using h

/-! ## Full quadratic derivative with a nonzero cross weight

Two equally likely types have total utilities x and −x for one product.
Its aggregate share is always 1/2. The fraction of its buyers of the second
type is 1/(1+exp x). Combine that survey prediction with a market residual 1+x.
For W with diagonal 2 and cross weights 1, the derivative at zero is
(5/2) · 1 + 2 · (−1/4) = 2. Both the direct taste and utility terms matter. -/

open MathEconLib.Examples.Econometrics.MixedLogitScore
open MathEconLib.Examples.Econometrics.MixedLogitAutomobile (denominator)

example : HasDerivAt (fun x : ℝ =>
    (1 + x) ^ 2 + (1 + x) * (1 / (1 + Real.exp x)) + (1 / (1 + Real.exp x)) ^ 2) 2 0 := by
  let mat (x : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => x
  let vec (x : ℝ) : Unit → ℝ := fun _ => x
  let δ := fun (x : ℝ) => vec x
  let μ := fun (x : ℝ) (i : Bool) => vec (if i then 0 else -2 * x)
  let w := fun _ : Bool => (1 : ℝ) / 2
  let r := fun (_ : Unit) (i : Bool) => vec (if i then 0 else 1)
  let m : (Unit ⊕ Unit) → ℝ → ℝ :=
    Sum.elim (fun _ x => 1 + x) (fun _ x => 1 / (1 + Real.exp x))
  let W : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := Matrix.of fun i j => if i = j then 2 else 1
  have hm : ∀ k, DifferentiableAt ℝ (m k) 0 := by
    rintro (k | k)
    · exact (differentiableAt_const _).add differentiableAt_id
    · exact (differentiableAt_const _).div
        ((differentiableAt_const _).add Real.differentiableAt_exp) (by norm_num)
  have prob (x : ℝ) : purchase (δ x) (μ x) false () = 1 / (1 + Real.exp x) := by
    simp only [purchase, denominator, δ, μ, vec, Fintype.sum_unique, Bool.false_eq_true,
      ite_false, show x + -2 * x = -x by ring, Real.exp_neg]
    field_simp
    exact add_comm _ _
  have hs (x : ℝ) : ∑ i, w i * purchase (δ x) (μ x) i () = 1 / 2 := by
    rw [Fintype.sum_bool, prob]
    simp [w, purchase, denominator, δ, μ, vec]
    field_simp
    ring
  have h := hasDerivAt_joint_GMM δ μ 0 w (fun _ _ => 0) (fun _ => vec 1) (vec (1 / 2))
    r (vec 0) (fun _ => ⟨1 / 2, by norm_num⟩) W m (mat 1) (mat 1)
    (fun i => vec (if i then 0 else -2)) (vec 1) (vec 1) (vec 0)
    (vec 0) (vec (5 / 2)) (vec (5 / 2)) (vec 12) 0 (fun _ => hasDerivAt_id' 0)
    (by
      intro i j
      cases i
      · simpa [μ, vec] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)
      · exact hasDerivAt_const _ _)
    (by intro k; norm_num [vec]) hm
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (Filter.Eventually.of_forall fun x j => hs x)
    (by
      apply Filter.Eventually.of_forall
      intro x k
      rw [surveyMass_eq_observed w _ _ (vec (1 / 2)) _ (fun _ => hs x)]
      norm_num [m, r, vec, dotProduct, Fintype.sum_bool, w, prob])
    (by
      norm_num [W, m, vec, mulVec, dotProduct, Fintype.sum_sum_type, Function.swap]
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul (5 / 2 : ℝ))
    (by
      ext
      norm_num [W, m, mat, vec, mulVec, dotProduct, Fintype.sum_sum_type,
        payoffGradient, r, purchase, denominator, w, δ, μ, Function.swap, Fintype.sum_bool])
  norm_num [m, W, vec, mulVec, dotProduct, Fintype.sum_sum_type, Function.swap,
    payoffGradient, r, purchase, denominator, w, δ, μ, Fintype.sum_bool] at h
  convert h using 1
  funext x
  ring
