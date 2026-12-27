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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact clients for Petrin calculus and matrix identities

The synthetic one-product examples retain nonzero slope and probability
responses. Each imported module is exercised through its public declarations.
-/

open Matrix
open scoped Topology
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

/-- One firm owns one of two inside products. At zero utilities, the firm's
product has probability one third on the full menu with the rival's product
and the outside good. The pricing inverse gives the log-cost derivative at zero. -/
example : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
  let select : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩
  let w : Unit → ℝ := fun _ => 1
  let q : Unit → Bool → ℝ := fun _ _ => 1 / 3
  let own : Matrix Unit Unit ℝ := fun _ _ => 1
  let a (x : ℝ) (_ : Unit) := (3 / 2) / (1 - x)
  let M := PetrinFull.pricing w own (a 0) (fun i j => q i (select j))
  have hentry (x : ℝ) (j k : Unit) :
      PetrinFull.pricing w own (a x) (fun i j => q i (select j)) j k = (1 / 3) / (1 - x) := by
    have hjk : j = k := Subsingleton.elim _ _
    norm_num [PetrinFull.pricing, w, own, q, a, hjk]
    ring
  have hinv : M⁻¹ * M = 1 :=
    PetrinFull.firm_pricing_inverse_mul select w (a 0) q
      (fun _ => by norm_num [w]) (fun _ => by norm_num [a])
      (fun _ _ => by norm_num [q]) (fun _ => by norm_num [q, Fintype.sum_bool])
  have hinv_entry (j k : Unit) : (M⁻¹) j k = 3 := by
    cases j
    cases k
    have h := congrFun (congrFun hinv ()) ()
    rw [Matrix.mul_apply, Fintype.sum_unique] at h
    change M⁻¹ () () * M () () = (1 : Matrix Unit Unit ℝ) () () at h
    have hm : M () () = 1 / 3 := by
      change PetrinFull.pricing w own (a 0) (fun i j => q i (select j)) () () = _
      rw [hentry]
      norm_num
    rw [hm, Matrix.one_apply_eq] at h
    linarith
  have hcont : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have hne : ∀ᶠ x : ℝ in 𝓝 0, 1 - x ≠ 0 := hcont.eventually_ne (by norm_num)
  have hpricing : ∀ᶠ x : ℝ in 𝓝 0,
      PetrinFull.pricing w own (a x) (fun i j => q i (select j)) *ᵥ
        ((fun _ => 2) - fun _ => 1 + x) = fun _ => 1 / 3 := by
    filter_upwards [hne] with x hx
    ext j
    simp [Matrix.mulVec, dotProduct, hentry]
    field_simp
    ring
  have ha (i : Unit) : HasDerivAt (fun x => a x i) (3 / 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (3 / 2 : ℝ)).div
      ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by norm_num) using 1
    norm_num
  have h := PetrinFull.log_cost_from_pricing w own a (fun _ i j => q i (select j))
    (fun _ => 3 / 2) (fun _ _ => 0) M⁻¹ (fun x _ => 1 + x)
    (fun _ => 2) (fun _ => 1 / 3) (fun _ => 1) 0
    ha (fun _ _ => hasDerivAt_const _ _) (fun _ => (hasDerivAt_id' _).const_add 1)
    hpricing hinv (fun _ => by norm_num) ()
  norm_num [w, own, q, a, hinv_entry, Matrix.mulVec, dotProduct] at h
  exact h
