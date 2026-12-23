/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.StochasticContinuation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Evaluating a stationary profile in a finite stochastic game

This file works with any finite set of players, finite states, and state-dependent finite
action sets. A stationary independent mixed profile induces a successor-state law at each
state. One period of play followed by a continuation table is a `β`-contraction in the
sup norm when `0 ≤ β < 1`. Its fixed point is the discounted payoff of the profile for one
reward function, and any trial table is within its one-step residual divided by `1 - β`.

For two players the induced law is the row `mixedTransitionRow` of
`MathEconLib.GameTheory.Strategic.StochasticContinuation`, by definition.

This is policy evaluation only. It does not assert existence of an equilibrium, a Shapley
value, or anything about history-dependent strategies, and it is not part of a
uniform-equilibrium proof.

## Main declarations

* `row`: successor-state law induced by an independent stationary profile.
* `row_eq_mixedTransitionRow`: two-player agreement with the existing row.
* `step_contractingWith`: one period of play is a `β`-contraction.
* `value`, `step_value`, `eq_value_of_step_eq`: the unique fixed point.
* `dist_value_le`: residual bound for a trial table.

## References

Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
39(10), 1095–1100. https://doi.org/10.1073/pnas.39.10.1095

## Tags

finite stochastic games, stationary strategies, policy evaluation, contraction
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

section General

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- The successor-state law induced at `s` by an independent stationary mixed profile. -/
def row (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s)) (s : S) :
    FinDist S :=
  FinDist.finMixture (FinDist.productD (σ s)) (P s)

/-- Continuation under the induced row is iterated finite expectation. -/
theorem expect_row (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
    (s : S) (v : S → ℝ) :
    (row P σ s).expect v = (FinDist.productD (σ s)).expect (fun a ↦ (P s a).expect v) :=
  FinDist.expect_finMixture _ _ _

/-- Averaging immediate reward plus discounted continuation over the profile separates into
expected reward plus discounted continuation under the induced row. -/
theorem expect_discountedContinuation (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (r : ∀ s, (∀ i, A s i) → ℝ) (s : S) (β : ℝ)
    (v : S → ℝ) :
    (FinDist.productD (σ s)).expect (fun a ↦ r s a + β * (P s a).expect v) =
      (FinDist.productD (σ s)).expect (r s) + β * (row P σ s).expect v := by
  rw [expect_row]
  let μ := FinDist.productD (σ s)
  let f : (∀ i, A s i) → ℝ := fun a ↦ (P s a).expect v
  change μ.expect (r s + β • f) = μ.expect (r s) + β • μ.expect f
  rw [FinDist.expect_add, FinDist.expect_smul]

/-- One period of play under `σ` with reward `r`, followed by continuation table `v`. -/
def step (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
    (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0) (v : S → ℝ) (s : S) : ℝ :=
  (FinDist.productD (σ s)).expect (r s) + (β : ℝ) * (row P σ s).expect v

variable (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

/-- One period of play is a `β`-contraction in the sup norm when `β < 1`. -/
theorem step_contractingWith (hβ : β < 1) : ContractingWith β (step P σ r β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, step, step, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  apply FinDist.abs_expect_sub_le_of_forall
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i

/-- The discounted payoff table of the stationary profile for reward `r`. -/
def value (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint _ (step_contractingWith P σ r β hβ)

/-- The value table solves the one-period recursion. -/
theorem step_value (hβ : β < 1) : step P σ r β (value P σ r β hβ) = value P σ r β hβ :=
  (step_contractingWith P σ r β hβ).fixedPoint_isFixedPt

/-- The recursion has no other solution. -/
theorem eq_value_of_step_eq (hβ : β < 1) {v : S → ℝ} (hv : step P σ r β v = v) :
    v = value P σ r β hβ :=
  (step_contractingWith P σ r β hβ).fixedPoint_unique hv

/-- A trial table is within its one-step residual divided by `1 - β` of the value. -/
theorem dist_value_le (hβ : β < 1) (v : S → ℝ) :
    dist v (value P σ r β hβ) ≤ dist v (step P σ r β v) / (1 - β) :=
  (step_contractingWith P σ r β hβ).dist_fixedPoint_le v

end General

section TwoPlayer

variable {S : Type*} [Fintype S] {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]

/-- For two players the induced row is the existing `mixedTransitionRow`. -/
theorem row_eq_mixedTransitionRow (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) :
    row P σ = mixedTransitionRow P σ :=
  rfl

end TwoPlayer

end MathEconLib.GameTheory.StrategicGame.StationaryEvaluation
