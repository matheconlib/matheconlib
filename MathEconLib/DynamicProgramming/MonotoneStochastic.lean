/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Choice.Value
public import MathEconLib.ForMathlib.Order.StrongSetOrder
import Mathlib.Tactic.Linarith

/-!
# Monotone values and greedy sets under stochastic transitions

Higher states retain all previously feasible actions. Monotone rewards and
transition expectations then give monotone discounted values. Ordering the
optimal actions also requires a comparison across actions. We use increasing
differences only on feasible pairs that could reverse the ordering.

The argument follows the monotone dynamic programming approach in Robert
Kirkby's [LeanEconomics](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/MonotonePolicies/MonotonePolicies/MonotoneDP.lean#L240-L285).
It uses the strong set order of Milgrom and Shannon (1994).
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.StochasticBellman

open Choice NNReal Filter

variable {S A : Type*} [Fintype S] [Preorder S] (M : Model S A) (β : ℝ≥0)
    (menus : ∀ ⦃s t⦄, s ≤ t → M.menu s ⊆ M.menu t)
    (reward : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, M.reward s a ≤ M.reward t a)
    (rows : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ v : S → ℝ, Monotone v →
      (M.row s a).expect v ≤ (M.row t a).expect v)

include menus reward rows

/-- Retaining a maximizing action from the lower state suffices to compare updates. -/
theorem monotone_bellman_of_monotone {v : S → ℝ} (hv : Monotone v) :
    Monotone (bellman M β v) := by
  intro s t h
  obtain ⟨a, ha, he⟩ := attained M β v s
  rw [he]
  exact (add_le_add (reward h a ha)
    (mul_le_mul_of_nonneg_left (rows h a ha v hv) β.coe_nonneg)).trans
      (score_le_bellman M β v t (menus h ha))

/-- The discounted optimum increases with the state. No order on actions is needed. -/
theorem monotone_valueFunction (hβ : β < 1) : Monotone (valueFunction M β hβ) := by
  have h (n : ℕ) : Monotone ((bellman M β)^[n] (0 : S → ℝ)) := by
    induction n with
    | zero => exact fun _ _ _ ↦ le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact monotone_bellman_of_monotone M β menus reward rows ih
  have ht := tendsto_pi_nhds.mp ((contracts M β hβ).tendsto_iterate_fixedPoint (0 : S → ℝ))
  exact fun s t hst ↦ le_of_tendsto_of_tendsto (ht s) (ht t)
    (Eventually.of_forall fun n ↦ h n hst)

/-- At the discounted fixed point, optimal sets rise in the strong set order.
For a lower-state action `a` and a higher-state action `b ≤ a`, strong menu
order makes both actions feasible in both states. Only these comparisons enter
the increasing-differences hypotheses. -/
theorem strongSetLE_greedy_of_primitives [LinearOrder A] (hβ : β < 1)
    (rise : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (↑(M.menu s) : Set A) ↑(M.menu t))
    (rinc : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ b ∈ M.menu t, b ≤ a →
      M.reward s a + M.reward t b ≤ M.reward t a + M.reward s b)
    (pinc : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ b ∈ M.menu t, b ≤ a →
      ∀ v : S → ℝ, Monotone v →
        (M.row s a).expect v + (M.row t b).expect v ≤
          (M.row t a).expect v + (M.row s b).expect v)
    {s t : S} (hst : s ≤ t) :
    StrongSetLE (ChoiceFunction.ofValue (score M β (valueFunction M β hβ) s) ↑(M.menu s))
      (ChoiceFunction.ofValue (score M β (valueFunction M β hβ) t) ↑(M.menu t)) := by
  intro a ha b hb
  rcases le_total a b with hab | hba
  · rw [inf_eq_left.mpr hab, sup_eq_right.mpr hab]
    exact ⟨ha, hb⟩
  rw [inf_eq_right.mpr hba, sup_eq_left.mpr hba]
  rw [ChoiceFunction.mem_ofValue] at ha hb ⊢
  rw [ChoiceFunction.mem_ofValue]
  obtain ⟨hbs, hat⟩ := rise hst ha.1 hb.1
  rw [inf_eq_right.mpr hba] at hbs
  rw [sup_eq_left.mpr hba] at hat
  let v := valueFunction M β hβ
  have hv := monotone_valueFunction M β menus reward rows hβ
  have hi : score M β v s a + score M β v t b ≤ score M β v t a + score M β v s b := by
    have hp := mul_le_mul_of_nonneg_left (pinc hst a ha.1 b hb.1 hba v hv) β.coe_nonneg
    simp only [mul_add] at hp
    unfold score
    linarith only [rinc hst a ha.1 b hb.1 hba, hp]
  have hs : score M β v s b ≤ score M β v s a := ha.2 hbs
  have ht : score M β v t a ≤ score M β v t b := hb.2 hat
  have es : score M β v s a ≤ score M β v s b := by linarith only [hi, ht]
  have et : score M β v t b ≤ score M β v t a := by linarith only [hi, hs]
  exact ⟨⟨hbs, fun _ hx ↦ (ha.2 hx).trans es⟩, ⟨hat, fun _ hx ↦ (hb.2 hx).trans et⟩⟩

end MathEconLib.DynamicProgramming.StochasticBellman
