/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Transport certificates for finite mixed Nash deviations

An unobserved finite payoff state has different laws in the nominal and actual game.
The players use the same finite independent action distributions in both games. A coupling
of the state laws bounds the change in each player's deviation gain directly: a state-dependent
payoff offset independent of the action profile incurs zero regret. Unlike a bound on two
separate payoff levels, the modulus may be specific to the incumbent and deviation.

There is no assertion of strategy-distance continuity, observed-state policies, or existence
of optimal transport plans. The finite coupling/expectation argument is classical.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {I Z : Type*} {A : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Fintype Z]

/-- The ex ante game when players choose without observing the finite payoff state. -/
def stateAverage (G : Z → StrategicGame I A ℝ) (μ : FinDist Z) : StrategicGame I A ℝ where
  payoff := fun i a ↦ μ.expect fun z ↦ (G z).payoff i a

/-- Independent mixed-action averaging commutes with averaging over payoff states. -/
theorem stateAverage_finiteExpectedPayoff (G : Z → StrategicGame I A ℝ) (μ : FinDist Z)
    (i : I) (σ : FiniteMixedStrategy A) :
    (stateAverage G μ).finiteExpectedPayoff i σ =
      μ.expect (fun z ↦ (G z).finiteExpectedPayoff i σ) := by
  classical
  let d := FinDist.productD σ
  change d.expect (fun a ↦ μ.expect fun z ↦ (G z).payoff i a) =
    μ.expect (fun z ↦ d.expect ((G z).payoff i))
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The gain from one mixed unilateral deviation in a fixed payoff state. -/
def stateDeviationGain (G : Z → StrategicGame I A ℝ) (σ : FiniteMixedStrategy A)
    (i : I) (τ : FinDist (A i)) (z : Z) : ℝ :=
  (G z).finiteExpectedPayoff i (Function.update σ i τ) - (G z).finiteExpectedPayoff i σ

/-- The gain in the state-average game is the state-average gain. -/
theorem stateAverage_deviationGain (G : Z → StrategicGame I A ℝ) (μ : FinDist Z)
    (σ : FiniteMixedStrategy A) (i : I) (τ : FinDist (A i)) :
    (stateAverage G μ).finiteExpectedPayoff i (Function.update σ i τ) -
      (stateAverage G μ).finiteExpectedPayoff i σ =
      μ.expect (stateDeviationGain G σ i τ) := by
  rw [stateAverage_finiteExpectedPayoff, stateAverage_finiteExpectedPayoff]
  symm
  exact FinDist.expect_sub _ _ _

/-- For any declared cost and supplied coupling, charge the transport of deviation gains,
not the transport of two separate payoff levels. -/
theorem stateAverage_deviationGap_le_transport [DecidableEq Z]
    (G : Z → StrategicGame I A ℝ) (p q : FinDist Z) (κ : FinDist (Z × Z))
    (hp : κ.map Prod.fst = p) (hq : κ.map Prod.snd = q)
    (σ : FiniteMixedStrategy A) (i : I) (τ : FinDist (A i))
    (cost : Z × Z → ℝ) (L : ℝ)
    (h : ∀ z z', stateDeviationGain G σ i τ z' - stateDeviationGain G σ i τ z ≤
      L * cost (z, z')) :
    (stateAverage G q).finiteExpectedPayoff i (Function.update σ i τ) -
      (stateAverage G q).finiteExpectedPayoff i σ ≤
    (stateAverage G p).finiteExpectedPayoff i (Function.update σ i τ) -
      (stateAverage G p).finiteExpectedPayoff i σ + L * κ.expect cost := by
  rw [stateAverage_deviationGain, stateAverage_deviationGain, ← hp, ← hq,
    FinDist.expect_map, FinDist.expect_map]
  have he := κ.expect_mono (fun e ↦ stateDeviationGain G σ i τ e.2 -
      stateDeviationGain G σ i τ e.1) (fun e ↦ L * cost e)
    (fun e ↦ h e.1 e.2)
  rw [FinDist.expect_sub] at he
  have hmul : κ.expect (fun e ↦ L * cost e) = L * κ.expect cost := by
    exact FinDist.expect_smul κ L cost
  rw [hmul] at he
  simp only [Function.comp_def]
  linarith

/-- All mixed unilateral deviations in an exact nominal equilibrium have actual gain at most
their player-specific transport tariff. This uses the native finite mixed Nash predicate. -/
theorem finiteMixedNash_transport [DecidableEq Z]
    (G : Z → StrategicGame I A ℝ) (p q : FinDist Z) (κ : FinDist (Z × Z))
    (hp : κ.map Prod.fst = p) (hq : κ.map Prod.snd = q)
    (σ : FiniteMixedStrategy A) (hN : (stateAverage G p).IsFiniteMixedNash σ)
    (cost : Z × Z → ℝ) (L : I → ℝ)
    (h : ∀ i τ z z', stateDeviationGain G σ i τ z' - stateDeviationGain G σ i τ z ≤
      L i * cost (z, z')) :
    ∀ i τ, (stateAverage G q).finiteExpectedPayoff i (Function.update σ i τ) ≤
      (stateAverage G q).finiteExpectedPayoff i σ + L i * κ.expect cost := by
  intro i τ
  have hn := (isFiniteMixedNash_iff _ _).mp hN i τ
  have ht := stateAverage_deviationGap_le_transport G p q κ hp hq σ i τ cost (L i) (h i τ)
  linarith

end MathEconLib.GameTheory.StrategicGame
