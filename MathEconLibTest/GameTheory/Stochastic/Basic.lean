/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Basic

/-!
# Tests for finite stochastic game Phase-1 definitions

One player, one state, two actions: action `true` pays `1`, action `false`
pays `0`, and the state never changes. Pins the payoff recursion, the average,
and a falsifier: always playing `false` is not a `0`-equilibrium at horizon
`1`, because deviating to `true` gains a full unit of average payoff.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.Stochastic.Basic

/-- One-player, one-state game where action `true` pays one per stage. -/
noncomputable def coinGame : StochasticGame Unit Unit (fun _ ↦ Bool) where
  payoff _ _ a := if a () then 1 else 0
  transition _ _ := FinDist.pure ()

instance : DecidableEq Unit := inferInstance

/-- Always play `true`. -/
noncomputable def alwaysTrue :
    StochasticGame.StrategyProfile (I := Unit) (S := Unit) (A := fun _ ↦ Bool) :=
  fun _ _ _ ↦ FinDist.pure true

/-- Always play `false`. -/
noncomputable def alwaysFalse :
    StochasticGame.StrategyProfile (I := Unit) (S := Unit) (A := fun _ ↦ Bool) :=
  fun _ _ _ ↦ FinDist.pure false

lemma alwaysTrue_total (n : ℕ)
    (h : StochasticGame.History (I := Unit) (S := Unit) (A := fun _ ↦ Bool)) :
    coinGame.expectedTotal n h () alwaysTrue () = n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
      rw [coinGame.expectedTotal_succ]
      have hmixed : coinGame.mixedAt alwaysTrue h () =
          fun _ ↦ FinDist.pure true := rfl
      rw [hmixed, StochasticGame.productD_pure_expect]
      have hpay : coinGame.payoff () () (fun _ ↦ true) = 1 := rfl
      have htrans : coinGame.transition () (fun _ ↦ true) = FinDist.pure () := rfl
      rw [hpay, htrans, FinDist.expect_pure, ih]
      push_cast
      ring

lemma alwaysFalse_total (n : ℕ)
    (h : StochasticGame.History (I := Unit) (S := Unit) (A := fun _ ↦ Bool)) :
    coinGame.expectedTotal n h () alwaysFalse () = 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [coinGame.expectedTotal_succ]
      have hmixed : coinGame.mixedAt alwaysFalse h () =
          fun _ ↦ FinDist.pure false := rfl
      rw [hmixed, StochasticGame.productD_pure_expect]
      have hpay : coinGame.payoff () () (fun _ ↦ false) = 0 := rfl
      have htrans : coinGame.transition () (fun _ ↦ false) = FinDist.pure () := rfl
      rw [hpay, htrans, FinDist.expect_pure, ih, add_zero]

example : coinGame.expectedTotal 3 [] () alwaysTrue () = 3 := by
  rw [alwaysTrue_total]; norm_num

example : coinGame.expectedAverage 3 () alwaysTrue () = 1 := by
  rw [StochasticGame.expectedAverage, alwaysTrue_total]; norm_num

example : coinGame.expectedAverage 0 () alwaysFalse () = 0 :=
  coinGame.expectedAverage_zero () alwaysFalse ()

/-- Falsifier: `alwaysFalse` is not a `0`-equilibrium at horizon `1`. -/
example : ¬ coinGame.IsEpsEquilibriumAt 0 1 () alwaysFalse := by
  intro h
  have hgain := h () (fun _ _ ↦ FinDist.pure true)
  have hdev : coinGame.deviate alwaysFalse () (fun _ _ ↦ FinDist.pure true) =
      alwaysTrue := by
    funext i h s
    cases i
    rfl
  rw [hdev, StochasticGame.expectedAverage, StochasticGame.expectedAverage,
    alwaysTrue_total, alwaysFalse_total] at hgain
  norm_num at hgain

/-- Positive control: `alwaysTrue` is a uniform `0`-equilibrium with target `1`. -/
example : coinGame.IsUniformEpsEquilibrium 0 1 () alwaysTrue (fun _ ↦ 1) := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have havg : coinGame.expectedAverage n () alwaysTrue () = 1 := by
    rw [StochasticGame.expectedAverage, alwaysTrue_total]
    field_simp
  constructor
  · intro i τ
    rw [havg, add_zero, StochasticGame.expectedAverage]
    refine (div_le_one hn').mpr ?_
    have hbound := coinGame.expectedTotal_le_of_payoff_le (c := 1)
      (fun i s a ↦ by by_cases ha : a () <;> simp [coinGame, ha])
      n [] () (coinGame.deviate alwaysTrue i τ) i
    simpa using hbound
  · intro i
    rw [havg]
    simp

#print axioms StochasticGame.isUniformEpsEquilibrium_mono
#print axioms StochasticGame.expectedTotal_succ

end MathEconLibTest.GameTheory.Stochastic.Basic
