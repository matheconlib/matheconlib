/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith

/-!
# Capitalizing capacity prices in a stochastic decision problem

An investment replaces operating model `M` with `N` on the same state space.
The up-front break-even cost is the difference in discounted operating values.
The project cost is paid once, outside both models. Each comparison starts in
the same state. This is immediate investment versus keeping the old technology.

* `value_gain_le_iff` screens an investment using the incumbent value table alone.
* `capacity_gain_le` converts a flow bound from resource prices into a capital
  bound. It needs the bound only along the new optimal rule.
* `capacity_gain_bounds` uses old prices along the new rule for the upper bound
  and new prices along the old rule for the lower bound. Each rule can induce a
  different transition law. Caps and prices can both depend on the state.

The price inequalities are hypotheses. Neither existence of supporting prices nor
comparability of two technologies follows from capacity data alone.
See [comparative statics and duality](https://github.com/matheconlib/matheconlib/issues/1031).
-/

@[expose] public section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)

private theorem gain_compare (U : S → ℝ)
    (h : ∀ i, ∃ a, score N β (valueFunction N β hβ) i a = valueFunction N β hβ i ∧
      score N β (valueFunction M β hβ) i a - valueFunction M β hβ i +
        (β : ℝ) * (N.row i a).expect U ≤ U i) (s : S) :
    valueFunction N β hβ s - valueFunction M β hβ s ≤ U s := by
  let x := valueFunction M β hβ
  let y := valueFunction N β hβ
  let d := fun i ↦ y i - x i - U i
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ d ⟨s, Finset.mem_univ _⟩
  apply sub_nonpos.mp
  refine (hm s (Finset.mem_univ _)).trans ?_
  obtain ⟨a, he, hu⟩ := h i
  have ht := (N.row i a).expect_mono d (fun _ ↦ d i) (fun j ↦ hm j (Finset.mem_univ _))
  rw [FinDist.expect_const, show d = fun j ↦ y j - x j - U j from rfl,
    FinDist.expect_sub, FinDist.expect_sub] at ht
  have hb : (β : ℝ) < 1 := hβ
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hb)
  dsimp only [score, d, x, y] at he hu ht ⊢
  linarith only [he, hu, mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/-- Exactly when a proposed table of up-front costs dominates the investment gain.
A certificate U bounds the sum of the one-step advantage at the incumbent value
and the discounted expected remaining budget, for every new feasible action. -/
theorem value_gain_le_iff (cost : S → ℝ) :
    (∀ s, valueFunction N β hβ s - valueFunction M β hβ s ≤ cost s) ↔
    ∃ U : S → ℝ, (∀ s, U s ≤ cost s) ∧ ∀ i, ∀ a ∈ N.menu i,
      score N β (valueFunction M β hβ) i a - valueFunction M β hβ i +
        (β : ℝ) * (N.row i a).expect U ≤ U i := by
  constructor
  · intro h
    refine ⟨fun s ↦ valueFunction N β hβ s - valueFunction M β hβ s, h, ?_⟩
    intro i a ha
    have he := score_le_bellman N β (valueFunction N β hβ) i ha
    rw [fixed, score] at he
    rw [FinDist.expect_sub, score]
    linarith only [he]
  · rintro ⟨U, hu, h⟩ s
    refine (gain_compare M N β hβ U ?_ s).trans (hu s)
    intro i
    obtain ⟨a, ha, he⟩ := attained N β (valueFunction N β hβ) i
    exact ⟨a, he.symm.trans (congrFun (fixed N β hβ) i), h i a ha⟩

variable {K : Type*} [Fintype K] (load : S → A → K → ℝ) (b b' : S → K → ℝ)

/-- Upper bound at incumbent prices. The support inequality compares the new
action's payoff, including continuation at incumbent values, with the incumbent
value plus the price of its excess loads. Only the chosen actions are needed.
The comparison uses the policy evaluation equation directly. To interpret a rule
as an optimal policy, also check that its actions belong to the relevant menus. -/
theorem capacity_gain_le (π : S → A) (p : S → K → ℝ) (U : S → ℝ)
    (ho : policyStep N β π (valueFunction N β hβ) = valueFunction N β hβ)
    (hf : ∀ i k, load i (π i) k ≤ b' i k) (hp : ∀ i k, 0 ≤ p i k)
    (hs : ∀ i, score N β (valueFunction M β hβ) i (π i) - valueFunction M β hβ i ≤
      ∑ k, p i k * (load i (π i) k - b i k))
    (hu : ∀ i, (∑ k, p i k * (b' i k - b i k)) +
      (β : ℝ) * (N.row i (π i)).expect U ≤ U i) (s : S) :
    valueFunction N β hβ s - valueFunction M β hβ s ≤ U s := by
  refine gain_compare M N β hβ U (fun i ↦ ⟨π i, congrFun ho i, ?_⟩) s
  refine (add_le_add ?_ le_rfl).trans (hu i)
  exact (hs i).trans (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (sub_le_sub (hf i k) le_rfl) (hp i k))

/-- Two-sided investment test. Capitalize each schedule of prices using the
transition law of the opposite rule. Changes in different caps may have opposite
signs. The two candidate bounds need only satisfy one-sided recursions. -/
theorem capacity_gain_bounds (π σ : S → A) (p q : S → K → ℝ) (L U : S → ℝ)
    (ho : policyStep M β π (valueFunction M β hβ) = valueFunction M β hβ)
    (hn : policyStep N β σ (valueFunction N β hβ) = valueFunction N β hβ)
    (hf : ∀ i k, load i (π i) k ≤ b i k) (hg : ∀ i k, load i (σ i) k ≤ b' i k)
    (hp : ∀ i k, 0 ≤ p i k) (hq : ∀ i k, 0 ≤ q i k)
    (hs : ∀ i, score N β (valueFunction M β hβ) i (σ i) - valueFunction M β hβ i ≤
      ∑ k, p i k * (load i (σ i) k - b i k))
    (ht : ∀ i, score M β (valueFunction N β hβ) i (π i) - valueFunction N β hβ i ≤
      ∑ k, q i k * (load i (π i) k - b' i k))
    (hl : ∀ i, L i ≤ (∑ k, q i k * (b' i k - b i k)) +
      (β : ℝ) * (M.row i (π i)).expect L)
    (hu : ∀ i, (∑ k, p i k * (b' i k - b i k)) +
      (β : ℝ) * (N.row i (σ i)).expect U ≤ U i) (s : S) :
    L s ≤ valueFunction N β hβ s - valueFunction M β hβ s ∧
    valueFunction N β hβ s - valueFunction M β hβ s ≤ U s := by
  refine ⟨?_, capacity_gain_le M N β hβ load b b' σ p U hn hg hp hs hu s⟩
  suffices valueFunction M β hβ s - valueFunction N β hβ s ≤ 0 - L s by linarith
  refine capacity_gain_le N M β hβ load b' b π q (fun i ↦ 0 - L i) ho hf hq ht ?_ s
  intro i
  rw [FinDist.expect_sub, FinDist.expect_const]
  have h := hl i
  simp only [mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith only [h]

end MathEconLib.DynamicProgramming.StochasticBellman
