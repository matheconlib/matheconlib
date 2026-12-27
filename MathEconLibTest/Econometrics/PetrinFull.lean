/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.PetrinFull
import MathEconLibExamples.Econometrics.PetrinCurvature
import MathEconLibExamples.Econometrics.PetrinPullback
import MathEconLibExamples.Econometrics.PetrinElasticities
import MathEconLibExamples.Econometrics.OrderedMarketReduction
import Mathlib.Tactic.NormNum

/-!
# Exact clients for Petrin calculus and matrix identities

The synthetic one-product examples retain nonzero slope and probability
responses. Each imported module is exercised through its public declarations.
-/

open Matrix
open MathEconLib.Examples.Econometrics

example : HasDerivAt (fun x : ℝ => x * x * (1 - x)) (1 / 4) (1 / 2) := by
  have h := PetrinFull.pricing_derivative
    (fun _ : Unit => (1 : ℝ)) (fun _ _ : Unit => (1 : ℝ))
    (fun x _ => x) (fun x _ _ => x) (fun _ => 1) (fun _ _ => 1) (1 / 2)
    (fun _ => hasDerivAt_id' _) (fun _ _ => hasDerivAt_id' _) () ()
  norm_num [PetrinFull.pricing] at h
  exact h

example : IsUnit (PetrinCurvature.curvature
    (fun _ : Unit => (1 : ℝ)) (fun _ => 2) (fun _ _ : Unit => (1 : ℝ) / 2)) := by
  apply PetrinCurvature.curvature_isUnit
  all_goals intro; norm_num

example : (∑ j : Unit, ∑ k : Unit,
    (3 : ℝ) * (2 * (1 / 2) * ((if j = k then 1 else 0) - 1 / 2)) * 5) = 15 / 2 := by
  have h := PetrinPullback.block_value
    (fun _ : Unit => (1 : ℝ) / 2) (fun _ => 3) (fun _ => 5) 2
  convert h using 1; norm_num

example : HasDerivAt (fun x : ℝ => -4 * (x * x * (1 - x))) (-1) (1 / 2) := by
  have h := PetrinElasticities.own_price_elasticity_derivative
    (fun _ : Unit => (1 : ℝ)) (fun x _ => x) (fun x _ => x)
    (fun _ => 1) (fun _ => 1) 2 (1 / 2) (1 / 2)
    (fun _ => hasDerivAt_id' _) (fun _ => hasDerivAt_id' _)
  norm_num at h
  simpa only [neg_mul] using h


/-- Two markets return covariance contributions 2 and 3 and retain instrument
residuals 4 and 5. The global scalar inverse-covariance weight is 1/5.
The weighted residual vector is assembled in market order despite reversed replies. -/
example : OrderedMarketReduction.twoPass [false, true] [true, false] [true, false]
    (fun i => ((if i then 3 else 2 : ℝ), (if i then 5 else 4 : ℝ)))
    (fun _ => (0, 0)) (fun a x => a + x) 0 (fun x => x⁻¹)
    (fun w _ s => [w * s]) (fun _ => []) (fun a x => a ++ x) [] =
      [4 / 5, 1] := by
  have perm : ([true, false] : List Bool).Perm [false, true] :=
    List.Perm.swap _ _ _
  have complete : ∀ i : Bool, i ∈ [false, true] := by
    intro i
    cases i <;> simp
  have h := OrderedMarketReduction.twoPass_eq_serial
    [false, true] [true, false] [true, false] complete perm perm
    (fun i => ((if i then 3 else 2 : ℝ), (if i then 5 else 4 : ℝ)))
    (fun _ => (0, 0))
    (fun i => ((if i then 3 else 2 : ℝ), (if i then 5 else 4 : ℝ)))
    (fun _ _ => rfl) (fun a x => a + x) 0 (fun x => x⁻¹)
    (fun w _ s => [w * s]) (fun w _ s => [w * s]) (fun _ _ _ => rfl)
    (fun _ => []) (fun a x => a ++ x) []
  exact h.trans (by norm_num)
