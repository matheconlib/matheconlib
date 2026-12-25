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
# Stationary evaluation with three players

A pure three-player profile selects the transition row at its joint action. In a one-state
game with reward one and discount one half, the value is two. At discount one the recursion
has two different solutions, so the strict bound `β < 1` cannot be dropped from uniqueness.

For the deviation bound, two players choose a bit at one state and player zero is paid one
when its own bit is on. Everyone off is worth zero. Player zero switching on gains one in
one period against that table and `1 / (1 - β)` in total for every `β < 1`, so the factor
`1 / (1 - β)` in `value_le_add_of_step_le` cannot be lowered.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLibTest.GameTheory.StationaryEvaluation

private noncomputable def rows (s : Fin 2) (a : Fin 3 → Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if a 0 = a 2 then s else 1)

/-- A pure three-player profile selects the transition row at its joint action. -/
example (s : Fin 2) (a : Fin 3 → Fin 2) :
    StrategicGame.mixedTransitionRow (I := Fin 3) (A := fun _ _ ↦ Fin 2) rows
      (fun _ i ↦ FinDist.pure (a i)) s = rows s a := by
  rw [StrategicGame.mixedTransitionRow, FinDist.productD_pure,
    FinDist.finMixture_pure_left]

private noncomputable def stay (_ : Unit) (_ : Fin 3 → Unit) : FinDist Unit := FinDist.pure ()

private noncomputable def still (_ : Unit) (_ : Fin 3) : FinDist Unit := FinDist.pure ()

private noncomputable def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

/-- Reward one forever at discount one half is worth two. -/
example :
    StrategicGame.StationaryEvaluation.value (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
      (fun _ _ ↦ 1) half half_lt_one = fun _ ↦ 2 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay
      still (fun _ _ ↦ 1) half (fun _ ↦ 2) = fun _ ↦ 2 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const]
    change (1 : ℝ) + (1 / 2 : ℝ) * 2 = 2
    norm_num
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one h).symm

/-- At discount one, zero reward is solved by both the zero table and the one table. -/
example :
    StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 0) 1 (fun _ ↦ 0) = (fun _ ↦ 0) ∧
      StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 0) 1 (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (fun _ ↦ (0 : ℝ)) ≠ (fun (_ : Unit) ↦ (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, NNReal.coe_one,
      mul_zero, zero_add]
  · funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, NNReal.coe_one,
      one_mul, zero_add]
  · intro h
    have := congrFun h ()
    norm_num at this

private noncomputable def stay2 (_ : Unit) (_ : Fin 2 → Bool) : FinDist Unit := FinDist.pure ()

private noncomputable def off (_ : Unit) (_ : Fin 2) : FinDist Bool := FinDist.pure false

private noncomputable def switch (_ : Unit) (i : Fin 2) : FinDist Bool :=
  FinDist.pure (decide (i = 0))

private def pay (_ : Unit) (a : Fin 2 → Bool) : ℝ := if a 0 then 1 else 0

private lemma off_value (β : ℝ≥0) (hβ : β < 1) :
    StrategicGame.StationaryEvaluation.value (I := Fin 2) (A := fun _ _ ↦ Bool) stay2 off pay
      β hβ = fun _ ↦ 0 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 2) (A := fun _ _ ↦ Bool) stay2
      off pay β (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, mul_zero,
      add_zero]
    rw [show off s = fun _ ↦ FinDist.pure false from rfl, FinDist.productD_pure,
      FinDist.expect_pure]
    simp [pay]
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ hβ h).symm

private lemma switch_value (β : ℝ≥0) (hβ : β < 1) :
    StrategicGame.StationaryEvaluation.value (I := Fin 2) (A := fun _ _ ↦ Bool) stay2 switch
      pay β hβ = fun _ ↦ 1 / (1 - (β : ℝ)) := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 2) (A := fun _ _ ↦ Bool) stay2
      switch pay β (fun _ ↦ 1 / (1 - (β : ℝ))) = fun _ ↦ 1 / (1 - (β : ℝ)) := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const]
    rw [show switch s = fun i ↦ FinDist.pure (decide (i = 0)) from rfl, FinDist.productD_pure,
      FinDist.expect_pure]
    change (if decide ((0 : Fin 2) = 0) then (1 : ℝ) else 0) +
      (β : ℝ) * (1 / (1 - (β : ℝ))) = 1 / (1 - (β : ℝ))
    have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
    have hne : (1 : ℝ) - β ≠ 0 := by linarith
    norm_num
    field_simp
    ring
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ hβ h).symm

/-- For every `β < 1`, the one-step gain is one and the total gain is `1 / (1 - β)`. -/
example (β : ℝ≥0) (hβ : β < 1) :
    (∀ s, StrategicGame.StationaryEvaluation.step (I := Fin 2) (A := fun _ _ ↦ Bool) stay2
        switch pay β (StrategicGame.StationaryEvaluation.value (I := Fin 2)
          (A := fun _ _ ↦ Bool) stay2 off pay β hβ) s ≤
        StrategicGame.StationaryEvaluation.value (I := Fin 2) (A := fun _ _ ↦ Bool) stay2 off
          pay β hβ s + 1) ∧
      StrategicGame.StationaryEvaluation.value (I := Fin 2) (A := fun _ _ ↦ Bool) stay2 switch
          pay β hβ () =
        StrategicGame.StationaryEvaluation.value (I := Fin 2) (A := fun _ _ ↦ Bool) stay2 off
          pay β hβ () + 1 / (1 - (β : ℝ)) := by
  rw [off_value β hβ, switch_value β hβ]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, mul_zero,
      add_zero]
    rw [show switch s = fun i ↦ FinDist.pure (decide (i = 0)) from rfl, FinDist.productD_pure,
      FinDist.expect_pure]
    change (if decide ((0 : Fin 2) = 0) then (1 : ℝ) else 0) ≤ 0 + 1
    norm_num
  · change (1 / (1 - (β : ℝ)) : ℝ) = 0 + 1 / (1 - (β : ℝ))
    simp

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.StationaryEvaluation.step_contractingWith
#print axioms StrategicGame.StationaryEvaluation.eq_value_of_step_eq
#print axioms StrategicGame.StationaryEvaluation.dist_value_le
#print axioms StrategicGame.StationaryEvaluation.value_le_of_step_le
#print axioms StrategicGame.StationaryEvaluation.value_le_add_of_step_le
#print axioms StrategicGame.StationaryEvaluation.value_le_of_step_le_value

end MathEconLibTest.GameTheory.StationaryEvaluation
