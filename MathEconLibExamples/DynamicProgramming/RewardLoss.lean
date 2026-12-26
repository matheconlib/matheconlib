/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.RewardLoss
public import MathEconLibExamples.DynamicProgramming.Harvest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Omitting a pumping cost under uncertain recharge

A well stores one unit. Waiting when full preserves it. After pumping, or when
already empty, it refills with probability `p` next period. Pumping is unavailable
when empty. A regulator overlooks a real cost `d` per unit, such as downstream harm.
The correction to the reported reward is therefore `-d` on extraction.

Over all reported rewards and all optimal responses to those reports, the greatest
loss is the cost of the initial stock plus the discounted cost of all subsequent
recharges under immediate pumping. The same report can attain both state bounds
because a tie can be resolved in favor of pumping. This is a worst-case comparison,
not a prediction of the response to a specified crop price.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.Examples.DynamicProgramming.RewardLoss

noncomputable section

/-- State true means full. Action true pumps one unit. Reuse the Harvest coin. -/
def well (p : Harvest.Prob) (d : ℝ) : Model Bool Bool where
  menu s := if s then Finset.univ else {false}
  available s := ⟨false, by cases s <;> simp⟩
  reward _ a := if a then -d else 0
  row s a := if s && !a then FinDist.pure true else Harvest.coin p

variable (β : ℝ≥0) (hβ : β < 1) (p : Harvest.Prob) {d : ℝ}

private theorem solve (M : Model Bool Bool) (x : Bool → ℝ)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β x s a ≤ x s)
    (ht : ∀ s, ∃ a ∈ M.menu s, score M β x s a = x s) :
    valueFunction M β hβ = x := by
  symm
  apply (contracts M β hβ).fixedPoint_unique
  funext s
  obtain ⟨a, ha, he⟩ := attained M β x s
  obtain ⟨b, hb, ht⟩ := ht s
  exact le_antisymm (he.trans_le (hu s a ha))
    (ht.symm.trans_le (score_le_bellman M β x s hb))

/-- Exact correction range for every recharge probability and discount below one. -/
theorem well_width (hd : 0 ≤ d) :
    valueFunction (well p d) β hβ +
      valueFunction { well p d with reward := -(well p d).reward } β hβ =
      fun s ↦ (if s then d else 0) + (β : ℝ) * p.val * d / (1 - (β : ℝ)) := by
  have hz : valueFunction (well p d) β hβ = 0 := by
    apply solve
    · intro s a _
      cases a <;> simp [score, well, show (0 : Bool → ℝ) = fun _ ↦ 0 from rfl,
        FinDist.expect_const, hd]
    · intro s
      refine ⟨false, by cases s <;> simp [well], ?_⟩
      simp [score, well, show (0 : Bool → ℝ) = fun _ ↦ 0 from rfl, FinDist.expect_const]
  rw [hz, zero_add]
  let K := (β : ℝ) * p.val * d / (1 - (β : ℝ))
  let x := fun s : Bool ↦ (if s then d else 0) + K
  have hb : (β : ℝ) < 1 := hβ
  have hk : 0 ≤ K :=
    div_nonneg (mul_nonneg (mul_nonneg β.coe_nonneg p.property.1) hd) (sub_pos.mpr hb).le
  have he : (β : ℝ) * (Harvest.coin p).expect x = K := by
    have hc : K * (1 - (β : ℝ)) = (β : ℝ) * p.val * d :=
      div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    simp [FinDist.expect_eq_sum, Harvest.coin, FinDist.pmf, x]
    linarith only [hc]
  have hx : (β : ℝ) * (d + K) ≤ d + K := by
    simpa using mul_le_mul_of_nonneg_right hb.le (add_nonneg hd hk)
  apply solve β hβ _ x
  · intro s a ha
    cases s <;> cases a <;> simp [score, well, he, FinDist.expect_pure] at ha ⊢
    all_goals simp [x, hx]
  · intro s
    refine ⟨s, by cases s <;> simp [well], ?_⟩
    cases s <;> simp [score, well, he] <;> simp [x]

/-- A single policy can attain the loss bound at both initial stocks. -/
theorem worst_well_loss (hd : 0 ≤ d) :
    let M := well p d
    IsGreatest {loss : Bool → ℝ | ∃ (r : Bool → Bool → ℝ) (π : Bool → Bool) (w : Bool → ℝ),
      (∀ s, π s ∈ M.menu s) ∧
      policyStep { M with reward := r } β π (valueFunction { M with reward := r } β hβ) =
        valueFunction { M with reward := r } β hβ ∧
      policyStep { M with reward := r + M.reward } β π w = w ∧
      loss = valueFunction { M with reward := r + M.reward } β hβ - w}
      (fun s ↦ (if s then d else 0) + (β : ℝ) * p.val * d / (1 - (β : ℝ))) := by
  rw [← well_width β hβ p hd]
  exact worst_reward_loss (well p d) β hβ

end

end MathEconLib.Examples.DynamicProgramming.RewardLoss
