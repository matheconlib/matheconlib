/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public stationary evaluation interface

Import only the library umbrella, so a missing public export cannot be supplied by a test
or example. These checks pin the general signatures of the induced mixed transition row
and of stationary policy evaluation, including `step_value`, `step_mono`, and
`step_add_const`.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLibTest.GameTheory.StationaryEvaluationPublicImport

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

/-- The induced transition row is available for an arbitrary finite player type. -/
example (s : S) : FinDist S :=
  StrategicGame.mixedTransitionRow P σ s

/-- Continuation under the induced row is iterated finite expectation. -/
example (s : S) (v : S → ℝ) :
    (StrategicGame.mixedTransitionRow P σ s).expect v =
      (FinDist.productD (σ s)).expect (fun a ↦ (P s a).expect v) :=
  StrategicGame.expect_mixedTransitionRow P σ s v

/-- Discounted immediate and continuation payoffs separate under the mixed profile. -/
example (s : S) (β : ℝ) (v : S → ℝ) :
    (FinDist.productD (σ s)).expect (fun a ↦ r s a + β * (P s a).expect v) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.expect_discountedContinuation P σ r s β v

/-- The strategic-game adapter applies to an arbitrary finite player type. -/
example (s : S) (β : ℝ) (v : S → ℝ) (G : StrategicGame I (A s) ℝ) (i : I)
    (hpay : G.payoff i = fun a ↦ r s a + β * (P s a).expect v) :
    G.finiteExpectedPayoff i (σ s) =
      (FinDist.productD (σ s)).expect (r s) +
        β * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  StrategicGame.finiteExpectedPayoff_eq_discountedContinuation P σ r s β v G i hpay

/-- One period of play uses the induced mixed transition row. -/
example (v : S → ℝ) (s : S) :
    StrategicGame.StationaryEvaluation.step P σ r β v s =
      (FinDist.productD (σ s)).expect (r s) +
        (β : ℝ) * (StrategicGame.mixedTransitionRow P σ s).expect v :=
  rfl

/-- One period of play is a `β`-contraction when `β < 1`. -/
example (hβ : β < 1) :
    ContractingWith β (StrategicGame.StationaryEvaluation.step P σ r β) :=
  StrategicGame.StationaryEvaluation.step_contractingWith P σ r β hβ

/-- The value table is a fixed point of one period of play. -/
example (hβ : β < 1) :
    StrategicGame.StationaryEvaluation.step P σ r β
        (StrategicGame.StationaryEvaluation.value P σ r β hβ) =
      StrategicGame.StationaryEvaluation.value P σ r β hβ :=
  StrategicGame.StationaryEvaluation.step_value P σ r β hβ

/-- The fixed point is unique. -/
example (hβ : β < 1) {v : S → ℝ} (h : StrategicGame.StationaryEvaluation.step P σ r β v = v) :
    v = StrategicGame.StationaryEvaluation.value P σ r β hβ :=
  StrategicGame.StationaryEvaluation.eq_value_of_step_eq P σ r β hβ h

/-- A supersolution bounds the value. -/
example (hβ : β < 1) {w : S → ℝ} (h : StrategicGame.StationaryEvaluation.step P σ r β w ≤ w) :
    StrategicGame.StationaryEvaluation.value P σ r β hβ ≤ w :=
  StrategicGame.StationaryEvaluation.value_le_of_step_le P σ r β hβ h

/-- A profile cannot improve if its step does not improve the reference value. -/
example (hβ : β < 1) (τ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : ∀ s, StrategicGame.StationaryEvaluation.step P τ r β
        (StrategicGame.StationaryEvaluation.value P σ r β hβ) s ≤
      StrategicGame.StationaryEvaluation.value P σ r β hβ s) :
    StrategicGame.StationaryEvaluation.value P τ r β hβ ≤
      StrategicGame.StationaryEvaluation.value P σ r β hβ :=
  StrategicGame.StationaryEvaluation.value_le_of_step_le_value P σ r β hβ τ h

/-- One period of play is monotone in the continuation table. -/
example : Monotone (StrategicGame.StationaryEvaluation.step P σ r β) :=
  StrategicGame.StationaryEvaluation.step_mono P σ r β

/-- Adding a constant to the continuation table adds `β` times it after one period. -/
example (v : S → ℝ) (c : ℝ) :
    StrategicGame.StationaryEvaluation.step P σ r β (fun s ↦ v s + c) =
      fun s ↦ StrategicGame.StationaryEvaluation.step P σ r β v s + β * c :=
  StrategicGame.StationaryEvaluation.step_add_const P σ r β v c

/-- A trial table is within its one-step residual divided by `1 - β` of the value. -/
example (hβ : β < 1) (v : S → ℝ) :
    dist v (StrategicGame.StationaryEvaluation.value P σ r β hβ) ≤
      dist v (StrategicGame.StationaryEvaluation.step P σ r β v) / (1 - β) :=
  StrategicGame.StationaryEvaluation.dist_value_le P σ r β hβ v

/-- One-step gains of at most `ε` give total gains of at most `ε / (1 - β)`. -/
example (hβ : β < 1) (τ : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) {ε : ℝ}
    (h : ∀ s, StrategicGame.StationaryEvaluation.step P τ r β
        (StrategicGame.StationaryEvaluation.value P σ r β hβ) s ≤
      StrategicGame.StationaryEvaluation.value P σ r β hβ s + ε) (s : S) :
    StrategicGame.StationaryEvaluation.value P τ r β hβ s ≤
      StrategicGame.StationaryEvaluation.value P σ r β hβ s + ε / (1 - β) :=
  StrategicGame.StationaryEvaluation.value_le_add_of_step_le P σ r β hβ τ h s

end MathEconLibTest.GameTheory.StationaryEvaluationPublicImport

end
