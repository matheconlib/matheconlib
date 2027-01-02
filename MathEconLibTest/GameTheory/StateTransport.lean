/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.StateTransport
import Mathlib.Tactic.NormNum

/-! # Sharp mixed-policy transport control with a common payoff shift -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame

namespace MathEconLibTest.GameTheory.StateTransport

/-- A one-player strategic game with a genuinely mixed incumbent. The state change introduces
a common payoff shift of 100 and an action-dependent gain of two. -/
def games (z : Bool) : StrategicGame Unit (fun _ ↦ Bool) ℝ where
  payoff := fun _ a ↦ if z then 100 + (if a () then 2 else 0) else 0

def incumbent : FiniteMixedStrategy (fun _ : Unit ↦ Bool) := fun _ ↦ FinDist.uniform

def nominal : FinDist Bool := FinDist.pure false

def actual : FinDist Bool := FinDist.pure true

def shipment : FinDist (Bool × Bool) := FinDist.pure (false, true)

def distance (e : Bool × Bool) : ℝ := if e.1 = e.2 then 0 else 1

/-- The one-player product formula is the specialization used in the existing
`ConstrainedOccupancy.productD_unit_expect` proof. -/
private theorem single_expect (d : FinDist Bool) (f : (Unit → Bool) → ℝ) :
    (FinDist.productD (fun _ : Unit ↦ d)).expect f = d.expect (fun a ↦ f (fun _ ↦ a)) := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun x ↦ ?_
  have hp : (FinDist.productD (fun _ : Unit ↦ d)).pmf x = d.pmf (x ()) := by
    change (∏ i : Unit, d (x i)) = d (x ())
    rw [Fintype.prod_unique]
  rw [hp]
  rfl

theorem payoff_formula (z : Bool) (σ : FiniteMixedStrategy (fun _ : Unit ↦ Bool)) :
    (games z).finiteExpectedPayoff () σ = if z then 100 + 2 * (σ ()).pmf true else 0 := by
  classical
  have eq : σ = fun _ ↦ σ () := by funext u; cases u; rfl
  change (FinDist.productD σ).expect ((games z).payoff ()) = _
  rw [eq, single_expect]
  have hs := (σ ()).sum_one
  rw [Fintype.sum_bool] at hs
  cases z
  · simp [games, FinDist.expect_const]
  · simp [games, FinDist.expect_eq_sum, smul_eq_mul]
    change (σ ()) true + (σ ()) false = 1 at hs
    linarith

theorem margins : shipment.map Prod.fst = nominal ∧ shipment.map Prod.snd = actual := by
  constructor <;> apply FinDist.ext <;> intro z <;> cases z <;>
    norm_num [shipment, nominal, actual, FinDist.map_apply, Finset.sum_filter,
      Fintype.sum_prod_type, Fintype.sum_bool]

theorem exact_gain (τ : FinDist Bool) (z : Bool) :
    stateDeviationGain games incumbent () τ z = if z then 2 * τ.pmf true - 1 else 0 := by
  unfold stateDeviationGain
  rw [payoff_formula, payoff_formula]
  cases z <;> simp [incumbent, Fintype.card_bool]

theorem nominal_nash : (stateAverage games nominal).IsFiniteMixedNash incumbent := by
  rw [isFiniteMixedNash_iff]
  intro i τ
  cases i
  rw [stateAverage_finiteExpectedPayoff, stateAverage_finiteExpectedPayoff]
  simp [nominal, FinDist.expect_pure, payoff_formula]

theorem gain_modulus (i : Unit) (τ : FinDist Bool) (z z' : Bool) :
    stateDeviationGain games incumbent i τ z' - stateDeviationGain games incumbent i τ z ≤
      (1 : ℝ) * distance (z, z') := by
  cases i
  rw [exact_gain, exact_gain]
  have hn := τ.nonneg true
  have hs := τ.sum_one
  rw [Fintype.sum_bool] at hs
  have h0 := τ.nonneg false
  cases z <;> cases z' <;> norm_num [distance]

/-- Every mixed deviation costs at most one, although absolute payoff changes exceed 100. -/
theorem actual_regret_bound (τ : FinDist Bool) :
    (stateAverage games actual).finiteExpectedPayoff () (Function.update incumbent () τ) ≤
      (stateAverage games actual).finiteExpectedPayoff () incumbent + 1 := by
  have H := finiteMixedNash_transport games nominal actual shipment margins.1 margins.2
    incumbent nominal_nash distance (fun _ ↦ 1) gain_modulus () τ
  simpa [shipment, FinDist.expect_pure, distance] using H

/-- The incumbent is genuinely mixed and switching to pure true attains the transport tariff. -/
theorem sharp_regret :
    (incumbent ()).pmf true = 1 / 2 ∧
    (stateAverage games actual).finiteExpectedPayoff ()
      (Function.update incumbent () (FinDist.pure true)) -
      (stateAverage games actual).finiteExpectedPayoff () incumbent = shipment.expect distance := by
  constructor
  · norm_num [incumbent, FinDist.uniform_pmf]
  · rw [stateAverage_deviationGain]
    rw [actual, FinDist.expect_pure, exact_gain]
    norm_num [shipment, FinDist.expect_pure, distance]

end MathEconLibTest.GameTheory.StateTransport
