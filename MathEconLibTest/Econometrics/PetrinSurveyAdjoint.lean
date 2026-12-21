/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.PetrinSurveyAdjoint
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
