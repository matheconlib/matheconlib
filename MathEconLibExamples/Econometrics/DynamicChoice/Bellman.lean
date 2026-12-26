/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Choice at decision opportunities

A specification supplies payoffs until the next decision, continuation functionals
and a surplus at each state. The finite state assumption is used for the sup norm.
Actions need not be finite in the general theorem.

Tomasz Strzalecki (2025), *Stochastic Choice Theory*, chapters 8 and 12,
[dynamic discrete choice](https://doi.org/10.1017/9781009512749.017).
This stationary operator takes the state as sufficient. The finite-shock
construction makes the information restriction explicit.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

variable {S A : Type*}

/-- A common upper bound for score changes is also a bound for surplus changes. -/
structure Surplus (A : Type*) where
  /-- Ex ante utility as a function of the scores of all actions. -/
  eval : (A → ℝ) → ℝ
  /-- A common upper bound on score changes bounds the change in utility. -/
  compare : ∀ (u v : A → ℝ) (c : ℝ), (∀ a, u a ≤ v a + c) → eval u ≤ eval v + c

/-- Rewards can include lump sums and discounted flows. The continuation
already incorporates discounting. It can depend on the action and state. -/
structure Problem (S A : Type*) where
  /-- Current return, including all utility up to the next decision. -/
  reward : S → A → ℝ
  /-- Continuation functional, with discounting already included. -/
  future : S → A → (S → ℝ) → ℝ
  /-- Within-menu valuation at the current state. -/
  surplus : S → Surplus A

namespace Problem

variable (M : Problem S A)

/-- Payoff from committing to the current action only. -/
def score (v : S → ℝ) (s : S) (a : A) := M.reward s a + M.future s a v

/-- Value before observing transitory choice shocks. -/
def step (v : S → ℝ) (s : S) := (M.surplus s).eval (M.score v s)

variable [Fintype S]

/-- A common upper bound on the effect of a change in future values. -/
def Bound (q : ℝ≥0) : Prop :=
  ∀ s a v w, |M.future s a v - M.future s a w| ≤ (q : ℝ) * ‖v - w‖

private theorem upper {q : ℝ≥0} (hb : M.Bound q) (v w : S → ℝ) (s : S) :
    M.step v s ≤ M.step w s + (q : ℝ) * ‖v - w‖ := by
  apply (M.surplus s).compare
  intro a
  have ha := (abs_le.mp (hb s a v w)).2
  unfold score
  linarith only [ha]

theorem contracts {q : ℝ≥0} (hq : q < 1) (hb : M.Bound q) :
    ContractingWith q M.step := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg q.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hu := M.upper hb v w s
  have hl := M.upper hb w v s
  rw [norm_sub_rev] at hl
  constructor <;> linarith only [hu, hl]

/-- Conditional consumer value for the supplied future environment. -/
def value {q : ℝ≥0} (hq : q < 1) (hb : M.Bound q) : S → ℝ :=
  (M.contracts hq hb).fixedPoint _

theorem fixed {q : ℝ≥0} (hq : q < 1) (hb : M.Bound q) :
    M.step (M.value hq hb) = M.value hq hb :=
  (M.contracts hq hb).fixedPoint_isFixedPt

theorem existsUnique_value {q : ℝ≥0} (hq : q < 1) (hb : M.Bound q) :
    ∃! v, M.step v = v :=
  ⟨M.value hq hb, M.fixed hq hb, fun _ h => (M.contracts hq hb).fixedPoint_unique h⟩

end Problem

/-- A finite nonempty menu, with ties left unresolved. -/
def menuMax (m : Finset A) (hm : m.Nonempty) : Surplus A where
  eval u := m.sup' hm u
  compare u v c h := by
    apply Finset.sup'_le
    intro a ha
    exact (h a).trans (add_le_add (Finset.le_sup' v ha) (le_refl c))

/-- Log-sum-exp with unit scale and the common location constant normalized away. -/
def logSum [Fintype A] (u : A → ℝ) := Real.log (∑ a, Real.exp (u a))

theorem den_pos [Fintype A] [Nonempty A] (u : A → ℝ) :
    0 < ∑ a, Real.exp (u a) :=
  Finset.sum_pos (fun a _ => Real.exp_pos (u a)) Finset.univ_nonempty

/-- A unit-scale logit surplus. -/
def logit (A : Type*) [Fintype A] [Nonempty A] : Surplus A where
  eval := logSum
  compare u v c h := by
    have hs : ∑ a, Real.exp (u a) ≤ (∑ a, Real.exp (v a)) * Real.exp c := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (h a)
    have hl := Real.log_le_log (den_pos u) hs
    rw [Real.log_mul (den_pos v).ne' (Real.exp_pos c).ne', Real.log_exp] at hl
    exact hl

/-- A logit choice law on any finite nonempty action type. -/
def logitLaw [Fintype A] [Nonempty A] (u : A → ℝ) : FinDist A :=
  ⟨fun a => Real.exp (u a) / ∑ b, Real.exp (u b),
    fun a => (div_pos (Real.exp_pos _) (den_pos u)).le,
    by simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ (den_pos u).ne']⟩

end MathEconLib.Examples.Econometrics.DynamicChoice
