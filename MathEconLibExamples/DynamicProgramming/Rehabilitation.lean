/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rehabilitation versus incarceration

At each offense the planner incurs common social harm and chooses an intervention.
It pays the intervention cost now. A repeat offense next period renews the same
decision, while no repeat means permanent exit. The original offense harm is sunk.
All actions have the same period length. The return probabilities are inputs,
with no assumptions on the causal effects of either intervention.

We specialize the finite stochastic Bellman model to show that choosing afresh
at every return gives the least of the stationary discounted losses. We then
solve the binary comparison for the maximum premium and the required reduction
in recidivism. These formulas concern this stylized renewal model only.
-/

@[expose] public section

noncomputable section

open NNReal MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.StochasticBellman.Rehabilitation

/-- Current intervention cost and chance of a new offense next period. -/
structure Intervention where
  /-- Per-episode resource and other social costs, excluding offense harm. -/
  cost : ℝ≥0
  /-- Probability of returning to the decision state. -/
  risk : unitInterval

variable (β : ℝ≥0) (H : ℝ≥0) (a : Intervention)

/-- Discounted loss from the current offense onward under a repeated action. -/
def loss : ℝ := ((H : ℝ) + a.cost) / (1 - (β : ℝ) * a.risk.val)

private theorem denom_pos (hb : β < 1) : 0 < 1 - (β : ℝ) * a.risk.val := by
  have h : (β : ℝ) < 1 := by exact_mod_cast hb
  exact sub_pos.mpr ((mul_le_of_le_one_right β.coe_nonneg a.risk.property.2).trans_lt h)

/-- The renewal equation includes both the next offense and the next intervention. -/
theorem loss_eq (hb : β < 1) :
    loss β H a = (H : ℝ) + a.cost + (β : ℝ) * a.risk.val * loss β H a := by
  have he : loss β H a * (1 - (β : ℝ) * a.risk.val) = (H : ℝ) + a.cost :=
    div_mul_cancel₀ _ (denom_pos β a hb).ne'
  linarith only [he]

variable {A : Type*} [Fintype A] [Nonempty A] (menu : A → Intervention)

/-- State true is an offense. State false is absorbing with zero cost.
The action label at exit is immaterial. -/
def model : Model Bool A where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward s i := if s then -((H : ℝ) + (menu i).cost) else 0
  row s i := if s then FinDist.mixture (menu i).risk (.pure true) (.pure false)
    else .pure false

/-- Optimal social loss when intervention can be chosen anew after each offense. -/
def optimalLoss (hb : β < 1) : ℝ := -valueFunction (model H menu) β hb true

private theorem exit_value (hb : β < 1) : valueFunction (model H menu) β hb false = 0 := by
  obtain ⟨i, _, hi⟩ := attained (model H menu) β (valueFunction (model H menu) β hb) false
  rw [fixed _ _ hb] at hi
  simp only [score, model, Bool.false_eq_true, ↓reduceIte, FinDist.expect_pure, zero_add] at hi
  have h : (β : ℝ) < 1 := by exact_mod_cast hb
  apply (mul_eq_zero.mp (show (1 - (β : ℝ)) * valueFunction (model H menu) β hb false = 0 by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hi)).resolve_left (sub_pos.mpr h).ne'

private theorem score_gap (hb : β < 1) (i : A) :
    valueFunction (model H menu) β hb true -
      score (model H menu) β (valueFunction (model H menu) β hb) true i =
    (1 - (β : ℝ) * (menu i).risk.val) * (loss β H (menu i) - optimalLoss β H menu hb) := by
  rw [score, optimalLoss]
  simp only [model, ↓reduceIte, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  have hz := exit_value β H menu hb
  unfold model at hz
  rw [hz]
  linarith only [loss_eq β H (menu i) hb]

/-- The Bellman optimum is attained by repeating one intervention. -/
theorem optimalLoss_isLeast (hb : β < 1) :
    IsLeast (Set.range fun i ↦ loss β H (menu i)) (optimalLoss β H menu hb) := by
  constructor
  · obtain ⟨i, _, hi⟩ := attained (model H menu) β (valueFunction (model H menu) β hb) true
    rw [fixed _ _ hb] at hi
    have he := score_gap β H menu hb i
    rw [← hi, sub_self] at he
    exact ⟨i, sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (denom_pos β (menu i) hb).ne')⟩
  · rintro _ ⟨i, rfl⟩
    have h := score_le_bellman (model H menu) β (valueFunction (model H menu) β hb)
      true (a := i) (Finset.mem_univ _)
    rw [fixed _ _ hb] at h
    have he := sub_nonneg.mpr h
    rw [score_gap] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (denom_pos β (menu i) hb))

/-- Exact characterization of all optimal actions, including ties. -/
theorem optimal_iff (hb : β < 1) (i : A) :
    score (model H menu) β (valueFunction (model H menu) β hb) true i =
      valueFunction (model H menu) β hb true ↔
    ∀ j, loss β H (menu i) ≤ loss β H (menu j) := by
  have hl := optimalLoss_isLeast β H menu hb
  rw [eq_comm, ← sub_eq_zero, score_gap, mul_eq_zero, or_iff_right (denom_pos β (menu i) hb).ne',
    sub_eq_zero]
  constructor
  · intro hi j
    rw [hi]
    exact hl.2 ⟨j, rfl⟩
  · intro hi
    obtain ⟨j, hj⟩ := hl.1
    exact le_antisymm (hj ▸ hi j : loss β H (menu i) ≤ optimalLoss β H menu hb) (hl.2 ⟨i, rfl⟩)

variable (R I : Intervention)

/-- The per-episode premium in excess of break-even is the lifetime loss
difference scaled by the rehabilitation renewal denominator. -/
theorem loss_gap (hb : β < 1) :
    (1 - (β : ℝ) * R.risk.val) * (loss β H R - loss β H I) =
      (R.cost : ℝ) - I.cost - (β : ℝ) * (I.risk.val - R.risk.val) * loss β H I := by
  linarith only [loss_eq β H R hb, loss_eq β H I hb]

/-- The maximum premium equals the discounted fall in repeat-offense probability
times the full loss of returning under incarceration. -/
theorem loss_le_iff_premium (hb : β < 1) :
    loss β H R ≤ loss β H I ↔
      (R.cost : ℝ) - I.cost ≤ (β : ℝ) * (I.risk.val - R.risk.val) * loss β H I := by
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ (denom_pos β R hb), mul_zero,
    loss_gap β H R I hb, sub_nonpos]

/-- True selects rehabilitation and false incarceration. -/
def pair (rehab prison : Intervention) (chooseRehab : Bool) : Intervention :=
  if chooseRehab then rehab else prison

/-- The premium test characterizes Bellman optimality even when the planner
can switch interventions after a repeat offense. Equality permits rehabilitation. -/
theorem rehabilitation_optimal_iff (hb : β < 1) :
    score (model H (pair R I)) β (valueFunction (model H (pair R I)) β hb) true true =
      valueFunction (model H (pair R I)) β hb true ↔
    (R.cost : ℝ) - I.cost ≤ (β : ℝ) * (I.risk.val - R.risk.val) * loss β H I := by
  rw [optimal_iff, ← loss_le_iff_premium β H R I hb]
  simp [Bool.forall_bool, pair]

/-- Required absolute reduction in next-period recidivism. Division needs a
positive discount factor and a positive baseline episode loss. -/
theorem loss_le_iff_risk_reduction (hb : β < 1) (hβ : 0 < β)
    (hI : 0 < (H : ℝ) + I.cost) :
    loss β H R ≤ loss β H I ↔
      ((R.cost : ℝ) - I.cost) / ((β : ℝ) * loss β H I) ≤ I.risk.val - R.risk.val := by
  have hpos : 0 < (β : ℝ) * loss β H I :=
    mul_pos (by exact_mod_cast hβ) (div_pos hI (denom_pos β I hb))
  rw [loss_le_iff_premium β H R I hb, div_le_iff₀ hpos, mul_assoc, mul_left_comm]

/-- Without discount weight on future periods, only current intervention cost matters. -/
theorem loss_zero_le_iff : loss 0 H R ≤ loss 0 H I ↔ R.cost ≤ I.cost := by
  simp [loss]

/-- With certain recurrence under incarceration, discount one half and harm two,
incarceration at cost one ties prevention of all recurrence at cost four. -/
example :
    let prison : Intervention := ⟨1, ⟨1, by norm_num⟩⟩
    let rehab : Intervention := ⟨4, ⟨0, by norm_num⟩⟩
    loss (1 / 2) 2 prison = 6 ∧ loss (1 / 2) 2 rehab = 6 := by
  norm_num [loss]

/-- In the same example the dynamic choice admits every rehabilitation cost
up to and including four. -/
example (c : ℝ≥0) :
    let prison : Intervention := ⟨1, ⟨1, by norm_num⟩⟩
    let rehab : Intervention := ⟨c, ⟨0, by norm_num⟩⟩
    let M := model 2 (pair rehab prison)
    let v := valueFunction M (1 / 2) (by norm_num)
    score M (1 / 2) v true true = v true ↔ (c : ℝ) ≤ 4 := by
  dsimp only
  rw [rehabilitation_optimal_iff]
  norm_num [loss]

end MathEconLib.DynamicProgramming.StochasticBellman.Rehabilitation
