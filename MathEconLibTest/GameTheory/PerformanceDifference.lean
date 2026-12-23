/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Performance difference: controls

Three controls for the exact identity of
`MathEconLib.GameTheory.Strategic.StationaryEvaluation`.

* At `β = 1/2`, in the one-state reward-one game of the `StationaryEvaluation` tests,
  the transported residual series of the zero table sums to the value `2`, matching
  the sharpness example for the uniform bound.
* At `β = 0` the identity is one-step exactness: the value is the step of any table.
* A two-state falsifier: with a nonconstant residual bound `ε`, the state-dependent
  price at the cheap state is `-1`, strictly below the uniform price
  `ε_max / (1 - β) = 0`, and the bound is attained there.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLibTest.GameTheory.PerformanceDifference

open StrategicGame.StationaryEvaluation

private noncomputable def stay (_ : Unit) (_ : Fin 3 → Unit) : FinDist Unit :=
  FinDist.pure ()

private noncomputable def still (_ : Unit) (_ : Fin 3) : FinDist Unit :=
  FinDist.pure ()

private noncomputable def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

/-- Reward one forever at discount one half is worth two. -/
private lemma value_two :
    StrategicGame.StationaryEvaluation.value (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
      (fun _ _ ↦ 1) half half_lt_one = fun _ ↦ 2 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay
      still (fun _ _ ↦ 1) half (fun _ ↦ 2) = fun _ ↦ 2 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const]
    change (1 : ℝ) + (1 / 2 : ℝ) * 2 = 2
    norm_num
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one h).symm

/-- The exact identity at `β = 1/2`: the transported residual series of the zero table
sums to the whole value, as in the sharpness example for the uniform bound. -/
example :
    ∑' t, ((half : ℝ≥0) : ℝ) ^ t *
        (transport stay still)^[t]
          (residual stay still (fun _ _ ↦ 1) half (fun _ ↦ 0)) () = 2 := by
  rw [← value_sub_eq_tsum stay still (fun _ _ ↦ 1) half half_lt_one (fun _ ↦ 0) (),
    value_two]
  norm_num

/-- At `β = 0` the identity collapses to one-step exactness: the value is the step of
any candidate table. -/
example :
    StrategicGame.StationaryEvaluation.value (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 1) 0 zero_lt_one =
      StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 1) 0 (fun _ ↦ 5) := by
  have hstep : ∀ w : Unit → ℝ,
      StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 1) 0 w = fun _ ↦ 1 := by
    intro w
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const,
      NNReal.coe_zero, zero_mul, add_zero]
  rw [hstep]
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ zero_lt_one
    (hstep (fun _ ↦ 1))).symm

/-! ## The falsifier: a nonconstant residual bound beats the uniform price -/

private noncomputable def home (s : Fin 2) (_ : Fin 1 → Unit) : FinDist (Fin 2) :=
  FinDist.pure s

private noncomputable def only (_ : Fin 2) (_ : Fin 1) : FinDist Unit :=
  FinDist.pure ()

private def vtab : Fin 2 → ℝ := fun s ↦ if s = 0 then 2 else 1

private noncomputable def eps : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else -1 / 2

private lemma row_home (w : Fin 2 → ℝ) (s : Fin 2) :
    (StrategicGame.mixedTransitionRow (I := Fin 1) (A := fun _ _ ↦ Unit) home only s).expect
      w = w s := by
  have hσ : only s = fun _ ↦ FinDist.pure () := rfl
  have hP : home s (fun _ ↦ ()) = FinDist.pure s := rfl
  rw [StrategicGame.mixedTransitionRow, hσ, FinDist.productD_pure,
    FinDist.finMixture_pure_left, hP, FinDist.expect_pure]

private lemma transport_home (w : Fin 2 → ℝ) (s : Fin 2) :
    transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only w s = w s :=
  row_home w s

private lemma transport_home_iterate (t : ℕ) :
    (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps = eps := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    exact transport_home eps s

private lemma step_vtab (s : Fin 2) :
    StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home only
      (fun _ _ ↦ 0) half vtab s = (1 / 2 : ℝ) * vtab s := by
  have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
  simp only [StrategicGame.StationaryEvaluation.step, row_home, FinDist.expect_const,
    zero_add, hc]

private lemma residual_le_eps :
    residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab ≤ eps := by
  intro s
  have hs : residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab
      s = -(1 / 2 : ℝ) * vtab s := by
    change StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home
        only (fun _ _ ↦ 0) half vtab s - vtab s = _
    rw [step_vtab]
    ring
  rw [hs]
  fin_cases s
  · norm_num [vtab, eps]
  · norm_num [vtab, eps]

private lemma value_home_zero :
    StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home only
      (fun _ _ ↦ 0) half half_lt_one = fun _ ↦ 0 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, row_home, FinDist.expect_const,
      mul_zero, add_zero]
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one
    h).symm

/-- The state-dependent price at the cheap state: the transported `ε` series is `-1`. -/
private lemma price_one :
    ∑' t, ((half : ℝ≥0) : ℝ) ^ t *
        (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps 1 = -1 := by
  have hterm : ∀ t : ℕ, ((half : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps 1 =
        (1 / 2 : ℝ) ^ t * (-1 / 2) := by
    intro t
    have hε : eps 1 = -1 / 2 := by simp [eps]
    have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
    rw [transport_home_iterate t, hε, hc]
  rw [tsum_congr hterm, _root_.tsum_mul_right,
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).tsum_eq]
  norm_num

/-- The falsifier: at the cheap state the state-dependent bound is attained and is
strictly sharper than the uniform price `ε_max / (1 - β) = 0 / (1 - 1/2) = 0`. -/
example :
    StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home only
        (fun _ _ ↦ 0) half half_lt_one 1 ≤ vtab 1 + (-1) ∧
      (-1 : ℝ) < (0 : ℝ) / (1 - ((half : ℝ≥0) : ℝ)) := by
  have hb := value_le_add_tsum_of_residual_le home only (fun _ _ ↦ 0) half half_lt_one
    residual_le_eps (1 : Fin 2)
  rw [price_one] at hb
  have hc : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl
  refine ⟨hb, by rw [hc]; norm_num⟩

/-- A nonconstant cap need not improve every start: at the other absorbing state
the entire discounted cap series is zero, equal to the uniform price. -/
example :
    (∑' t, ((half : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps 0) =
      (0 : ℝ) / (1 - ((half : ℝ≥0) : ℝ)) := by
  have hterm : ∀ t : ℕ, ((half : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps 0 = 0 := by
    intro t
    rw [transport_home_iterate t]
    simp [eps]
  rw [tsum_congr hterm]
  simp

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.StationaryEvaluation.hasSum_value_sub
#print axioms StrategicGame.StationaryEvaluation.value_sub_eq_tsum
#print axioms StrategicGame.StationaryEvaluation.value_le_add_tsum_of_residual_le
#print axioms StrategicGame.StationaryEvaluation.value_ge_add_tsum_of_le_residual
#print axioms StrategicGame.StationaryEvaluation.value_le_add_const_of_residual_le
#print axioms StrategicGame.StationaryEvaluation.value_le_of_residual_nonpos
#print axioms StrategicGame.StationaryEvaluation.eq_value_of_residual_eq_zero

end MathEconLibTest.GameTheory.PerformanceDifference
