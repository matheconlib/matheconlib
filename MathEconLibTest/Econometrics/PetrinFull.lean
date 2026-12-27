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

The synthetic one-product examples exercise price-slope and probability
responses. The joint example holds purchase probabilities fixed while the price
slope changes. Each imported module is exercised through its public declarations.
-/

open Matrix
open MathEconLib.Examples.Econometrics

namespace PetrinJointTest

open scoped Topology BigOperators
open PetrinFull MixedLogitScore MixedLogitAutomobile PetrinSurveyAdjoint

/-- A fitted demand/supply coefficient and ten household-group ratios exercise
the joint theorem. The identity weight has a symmetric cross entry 1/2 between
the supply row and ratio zero. At zero the fitted coefficient is 1/8, weighted
market residuals are 1/8 and -1/8, and the criterion derivative is 1/4. -/
example :
    let weight : Matrix (Bool ⊕ Fin 10) (Bool ⊕ Fin 10) ℝ :=
      fun k l => (if k = l then 1 else 0) +
        (if k = Sum.inl false then if l = Sum.inr 0 then 1 / 2 else 0 else 0) +
        (if k = Sum.inr 0 then if l = Sum.inl false then 1 / 2 else 0 else 0)
    let coefficient := fun x : ℝ => (Real.log (1 + x) + 1 / 4) / 2
    let residual := fun x : ℝ =>
      Sum.elim (fun k : Bool => (if k then 0 else Real.log (1 + x)) - coefficient x)
        (fun _ : Fin 10 => (1 : ℝ) / 2)
    HasDerivAt (fun x => residual x ⬝ᵥ (weight *ᵥ residual x)) (1 / 4) 0 := by
  intro weight coefficient residual
  classical
  have weight_mulVec (v : Bool ⊕ Fin 10 → ℝ) (k) :
      (weight *ᵥ v) k = v k +
        (if k = Sum.inl false then v (Sum.inr 0) / 2 else 0) +
        (if k = Sum.inr 0 then v (Sum.inl false) / 2 else 0) := by
    simp only [weight, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
    simp [Finset.sum_ite_irrel, div_eq_mul_inv, mul_comm]
  have hq : ∀ i j : Unit, purchase (fun _ : Unit => (0 : ℝ))
      (fun _ _ : Unit => (0 : ℝ)) i j = 1 / 2 := by
    intros
    norm_num [purchase, denominator]
  have hpricing : ∀ _m : Unit, ∀ᶠ x : ℝ in 𝓝 0,
      pricing (fun _ : Unit => (1 : ℝ)) (fun _ _ : Unit => (1 : ℝ))
        (fun _ => 2 / (1 - x))
        (purchase (fun _ : Unit => 0) (fun _ _ : Unit => 0)) *ᵥ
        ((fun _ : Unit => (2 : ℝ)) - (fun _ => 1 + x)) = fun _ => 1 / 2 := by
    intro m
    filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ 1 by norm_num)] with x hx
    ext j
    simp [pricing, mulVec, dotProduct, hq]
    field_simp
    nlinarith
  have ha : HasDerivAt (fun x : ℝ => 2 / (1 - x)) 2 0 := by
    convert (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div
      ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by norm_num) using 1
    norm_num
  have hb : HasDerivAt coefficient (1 / 2) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_add 1).log
      (by norm_num)).add_const (1 / 4)).div_const 2 using 1
    norm_num
  have hW : weightᵀ = weight := by
    ext k l
    change weight l k = weight k l
    dsimp only [weight]
    split_ifs <;> simp_all
  have h := joint_profiled_ten_ratio_GMM
    (fun (_ : Unit) (_ : ℝ) (_ : Unit) => 0)
    (fun (_ : Unit) (_ : ℝ) (_ _ : Unit) => 0)
    (fun (_ : Unit) (x : ℝ) (_ : Unit) => 1 + x)
    (fun (_ : Unit) (x : ℝ) (_ : Unit) => 2 / (1 - x))
    (fun (_ _ : Unit) => 2)
    (fun (_ _ _ : Unit) => 1) (fun (_ _ _ : Unit) => 2)
    (fun (_ _ : Unit) => 2) (fun (_ _ : Unit) => 1 / 2)
    (fun (_ _ : Unit) => 0) (fun (_ _ : Unit) => 1)
    (fun (_ _ _ : Unit) => 0) (fun (_ _ : Unit) => 1)
    (fun (_ : Fin 10) (_ _ : Unit) => 1)
    (fun (_ : Fin 10) (_ _ : Unit) => 0)
    (fun (_ : Fin 10) (_ _ _ : Unit) => 1) (fun _ => 1)
    (fun _ => ⟨1, by norm_num⟩)
    (fun (k : Bool) (_ _ : Unit) => if k then 1 else 0)
    (fun (k : Bool) (_ _ : Unit) => if k then 0 else 1)
    (fun (_ : Bool) (_ : Unit) => 1) weight
    (fun (_ : Unit) => coefficient) (fun _ => 1 / 2) 0 1
    (fun _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _)
    (fun _ _ => (hasDerivAt_id' _).const_add 1) (fun _ _ => ha)
    hpricing
    (by
      intro m
      ext j k
      change (∑ l : Unit, (2 : ℝ) * pricing (fun _ : Unit => (1 : ℝ))
        (fun _ _ : Unit => (1 : ℝ)) (fun _ => 2 / (1 - 0))
        (purchase (fun _ : Unit => 0) (fun _ _ : Unit => 0)) l k) = _
      norm_num [pricing, hq])
    (by intros; norm_num)
    (Filter.Eventually.of_forall (by intros; norm_num [hq]))
    (by intros; norm_num)
    hW (fun _ => hb)
  dsimp only at h
  simp only [hq] at h
  norm_num [marketSurveyNumerator, marketSurveyMass, surveyMass,
    marketSurveyDirection, dotProduct, augmentedDesign, hq] at h
  have hn := h (by norm_num [weight_mulVec, coefficient])
  convert hn using 1
  · funext x
    simp [residual, coefficient, dotProduct, Fintype.sum_sum_type, weight_mulVec]
  · norm_num [weight, Fintype.sum_sum_type, residual, coefficient,
      Matrix.mulVec, dotProduct]

end PetrinJointTest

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
