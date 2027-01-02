/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Clock
public import MathEconLibExamples.Econometrics.DynamicChoice.Bellman
public import MathEconLib.DynamicProgramming.StochasticBellman

/-!
# Timing and stochastic transitions at decision opportunities

The setup return is paid at the current decision. A constant flow accrues until
the next decision, and the next state is drawn from the supplied stochastic row.
The factorized continuation assumes the discounted waiting-time factor is
independent of that next-state draw, conditional on current state and action.
For a deterministic delay this factorization is automatic; for an exponential
clock it is a modeling restriction. These stationary finite-state primitives may
be estimated or specified directly; the theorems do not establish calibration.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice.Timing

variable {S A : Type*} [Fintype S]

/-- Constant-flow and next-decision weights common across states and actions. -/
structure Model (S A : Type*) [Fintype S] where
  /-- Immediate lump sum associated with choosing an action. -/
  setup : S → A → ℝ
  /-- Constant utility per unit time until the next opportunity. -/
  flowRate : S → A → ℝ
  /-- Next-state law conditional on the current state and action. -/
  row : S → A → FinDist S
  /-- Ex ante value of the current menu of action scores. -/
  surplus : S → Surplus A
  /-- Expected discounted duration over which the flow is received. -/
  flowWeight : ℝ
  /-- Expected discount at the next decision. -/
  discount : ℝ

namespace Model

variable (M : Model S A)

/-- Convert the timing primitives to a problem at decision opportunities. -/
def problem : Problem S A where
  reward s a := M.setup s a + M.flowWeight * M.flowRate s a
  future s a v := M.discount * (M.row s a).expect v
  surplus := M.surplus

/-- Stochastic rows preserve a common bound on changes in continuation values. -/
theorem bound (h : 0 ≤ M.discount) : M.problem.Bound ⟨M.discount, h⟩ := by
  intro s a v w
  change |M.discount * (M.row s a).expect v -
    M.discount * (M.row s a).expect w| ≤ M.discount * ‖v - w‖
  rw [← mul_sub, abs_mul, abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ h
  exact (M.row s a).abs_expect_sub_le_of_forall v w
    (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i)

theorem existsUnique_value (h0 : 0 ≤ M.discount) (h1 : M.discount < 1) :
    ∃! v, M.problem.step v = v :=
  M.problem.existsUnique_value (q := ⟨M.discount, h0⟩) h1 (M.bound h0)

/-- A specified deterministic interval between decisions, with continuous flows. -/
def deterministic (ρ Δ : ℝ) : Model S A :=
  { M with
    flowWeight := Clock.deterministicFlow ρ Δ
    discount := Clock.deterministicDiscount ρ Δ }

/-- An independent exponential opportunity clock, with continuous flows. -/
def exponential (rate ρ : ℝ) : Model S A :=
  { M with
    flowWeight := Clock.exponentialFlow rate ρ
    discount := Clock.exponentialContinuation rate ρ }

theorem deterministic_reward {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (s : S) (a : A) :
    (M.deterministic ρ Δ).problem.reward s a =
      M.setup s a + ((1 - Real.exp (-ρ * Δ)) / ρ) * M.flowRate s a := by
  simp only [problem, deterministic, Clock.deterministicFlow_eq hρ hΔ,
    Clock.deterministicDiscount]

theorem exponential_reward {rate ρ : ℝ} (h : 0 < rate + ρ) (s : S) (a : A) :
    (M.exponential rate ρ).problem.reward s a =
      M.setup s a + (1 / (rate + ρ)) * M.flowRate s a := by
  simp only [problem, exponential, Clock.exponentialFlow_eq h]

theorem deterministic_future (ρ Δ : ℝ) (s : S) (a : A) (v : S → ℝ) :
    (M.deterministic ρ Δ).problem.future s a v =
      Real.exp (-ρ * Δ) * (M.row s a).expect v := rfl

theorem exponential_future {rate ρ : ℝ} (h : 0 < rate + ρ)
    (s : S) (a : A) (v : S → ℝ) :
    (M.exponential rate ρ).problem.future s a v =
      (rate / (rate + ρ)) * (M.row s a).expect v := by
  simp only [problem, exponential, Clock.exponentialContinuation_eq h]

theorem deterministic_existsUnique_value {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) :
    ∃! v, (M.deterministic ρ Δ).problem.step v = v :=
  (M.deterministic ρ Δ).existsUnique_value
    (Clock.deterministicDiscount_pos ρ Δ).le
    (Clock.deterministicDiscount_lt_one hρ hΔ)

theorem exponential_existsUnique_value {rate ρ : ℝ} (hrate : 0 < rate) (hρ : 0 < ρ) :
    ∃! v, (M.exponential rate ρ).problem.step v = v :=
  (M.exponential rate ρ).existsUnique_value
    (Clock.exponentialContinuation_pos hrate hρ).le
    (Clock.exponentialContinuation_lt_one hrate hρ)

end Model

/-- Ordinary discrete-time stochastic choice, with its return paid at the decision. -/
def ofStochastic (D : MathEconLib.DynamicProgramming.StochasticBellman.Model S A)
    (β : ℝ≥0) : Model S A where
  setup := D.reward
  flowRate := fun _ _ => 0
  row := D.row
  surplus s := menuMax (D.menu s) (D.available s)
  flowWeight := 0
  discount := β

/-- The standard stochastic Bellman operator is recovered exactly. -/
theorem ofStochastic_step (D : MathEconLib.DynamicProgramming.StochasticBellman.Model S A)
    (β : ℝ≥0) :
    (ofStochastic D β).problem.step =
      MathEconLib.DynamicProgramming.StochasticBellman.bellman D β := by
  funext v s
  simp only [Problem.step, Problem.score, Model.problem, ofStochastic, menuMax,
    zero_mul, add_zero, MathEconLib.DynamicProgramming.StochasticBellman.bellman,
    MathEconLib.DynamicProgramming.StochasticBellman.score]
  rfl

end MathEconLib.Examples.Econometrics.DynamicChoice.Timing
