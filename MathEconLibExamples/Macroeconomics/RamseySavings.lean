/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic

/-!
# Finite Ramsey consumption and savings

A state records installed capital; a feasible action purchases the next
capital state out of current resources. Utility depends on the remaining
consumption. The existing deterministic finite Bellman API supplies the
discounted fixed point, exact deviation comparison and residual estimates.

With linear utility and full affordability, a state-independent reduced
score determines the next capital choice. Its maximizing score gives an
exact closed form for the value function. The closed form is not valid
for state-dependent constrained menus.

This is a discrete budget model inspired by Ramsey's 1928 intertemporal
savings problem (*A Mathematical Theory of Saving*, Economic Journal).
It makes no continuous-time Euler equation, transversality, or lifetime
verification claim. The model and results are stated in the native
finite Bellman solution semantics.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.RamseySavings

open MathEconLib.DynamicProgramming NNReal

variable {S : Type*} [Fintype S]

/-- Consumption after purchasing next capital. -/
def consumption (resources cost : S → ℝ) (k j : S) : ℝ := resources k - cost j

/-- A finite capital-choice economy with exactly the affordable choices.
Every state must have at least one feasible next capital. -/
def model (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) : FiniteDecisionProblem S S where
  feasible := fun k => Finset.univ.filter fun j => cost j ≤ resources k
  feasible_nonempty := fun k => by
    obtain ⟨j, hj⟩ := hmenu k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  reward := fun k j => u (consumption resources cost k j)
  transition := fun _ j => j

/-- Feasibility is the actual budget inequality, equivalently
nonnegative consumption. -/
theorem mem_menu_iff (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) (k j : S) :
    j ∈ (model resources cost u hmenu).feasible k ↔ 0 ≤ consumption resources cost k j := by
  simp [model, consumption, sub_nonneg]

/-- Exact comparison of next-capital choices: current utility sacrifice
is traded against the discounted continuation gain. -/
theorem objective_gap (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) (β : ℝ≥0)
    (v : S → ℝ) (k a b : S) :
    (model resources cost u hmenu).objective β v k a -
      (model resources cost u hmenu).objective β v k b =
      u (consumption resources cost k a) - u (consumption resources cost k b) +
        (β : ℝ) * (v a - v b) := by
  simp only [model, FiniteDecisionProblem.objective]
  ring

/-- A feasible one-step deviation followed by the optimal continuation
cannot increase the Bellman solution. The gap is zero for a maximizing
choice, including tied choices. -/
theorem deviation_loss_nonneg (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) (β : ℝ≥0) (hβ : β < 1)
    (k a : S) (ha : cost a ≤ resources k) :
    let D := model resources cost u hmenu
    0 ≤ D.valueFunction β hβ k -
      (u (consumption resources cost k a) + (β : ℝ) * D.valueFunction β hβ a) := by
  let D := model resources cost u hmenu
  have hm : a ∈ D.feasible k := by simp [D, model, ha]
  have h := D.objective_le_bellman β (D.valueFunction β hβ) k hm
  rw [D.bellman_valueFunction β hβ] at h
  exact sub_nonneg.mpr h

/-- Exact optimality test for a feasible purchased capital state:
every feasible alternative's discounted continuation gain is at most
its current consumption utility loss. -/
theorem optimal_iff_tradeoff (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) (β : ℝ≥0) (hβ : β < 1)
    (k a : S) (ha : cost a ≤ resources k) :
    let D := model resources cost u hmenu
    let V := D.valueFunction β hβ
    V k = u (consumption resources cost k a) + (β : ℝ) * V a ↔
      ∀ b, cost b ≤ resources k →
        (β : ℝ) * (V b - V a) ≤
          u (consumption resources cost k a) - u (consumption resources cost k b) := by
  let D := model resources cost u hmenu
  let V := D.valueFunction β hβ
  have hm : a ∈ D.feasible k := by simp [D, model, ha]
  have hf : D.bellman β V k = V k := congrFun (D.bellman_valueFunction β hβ) k
  constructor
  · intro he b hb
    change V k = u (consumption resources cost k a) + (β : ℝ) * V a at he
    change (β : ℝ) * (V b - V a) ≤
      u (consumption resources cost k a) - u (consumption resources cost k b)
    have hb' : b ∈ D.feasible k := by simp [D, model, hb]
    have h := D.objective_le_bellman β V k hb'
    rw [hf, he] at h
    dsimp [D, model, FiniteDecisionProblem.objective] at h
    linarith
  · intro h
    have hmax : ∀ b ∈ D.feasible k, D.objective β V k b ≤ D.objective β V k a := by
      intro b hb
      have hb' : cost b ≤ resources k := by simpa [D, model] using hb
      have hh := h b hb'
      dsimp [D, model, FiniteDecisionProblem.objective]
      linarith
    exact hf.symm.trans (D.bellman_eq_of_isMax β V k hm hmax)

/-- Signed Bellman residual spread yields a two-sided bound on the true
utility/continuation tradeoff. This is a native economic consumer of
the Bellman relative-error theorem. -/
theorem tradeoff_error_bound (resources cost : S → ℝ) (u : ℝ → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k) (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (δ : ℝ)
    (hr : ∀ x y, let D := model resources cost u hmenu
      (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ) (a b : S) :
    let V := (model resources cost u hmenu).valueFunction β hβ
    |(β : ℝ) * (v a - v b) - (β : ℝ) * (V a - V b)| ≤
      (β : ℝ) * (δ / (1 - (β : ℝ))) := by
  let D := model resources cost u hmenu
  have hab := mul_le_mul_of_nonneg_left
    (D.relative_error_le_of_residual β hβ v hr a b) β.coe_nonneg
  have hba := mul_le_mul_of_nonneg_left
    (D.relative_error_le_of_residual β hβ v hr b a) β.coe_nonneg
  rw [abs_le]
  constructor
  · linarith only [hba]
  · linarith only [hab]

/-- Closed-form next-capital score for linear utility. No state-dependent
affordability restriction enters this score. -/
def reducedScore (resources cost : S → ℝ) (β : ℝ≥0) (j : S) : ℝ :=
  (β : ℝ) * resources j - cost j

/-- At full affordability and linear utility, purchasing any next
capital that maximizes the reduced score gives the exact Bellman value.
The discount is strictly below one; no smallness condition on the
production return is needed. -/
theorem full_affordability_value (resources cost : S → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k)
    (hall : ∀ k j, cost j ≤ resources k) (β : ℝ≥0) (hβ : β < 1)
    (a : S) (hmax : ∀ j, reducedScore resources cost β j ≤ reducedScore resources cost β a) :
    (model resources cost id hmenu).valueFunction β hβ =
      fun k => resources k + reducedScore resources cost β a / (1 - (β : ℝ)) := by
  let D := model resources cost id hmenu
  let C := reducedScore resources cost β a / (1 - (β : ℝ))
  let v : S → ℝ := fun k => resources k + C
  have hn : 1 - (β : ℝ) ≠ 0 := (sub_pos.mpr (show (β : ℝ) < 1 from hβ)).ne'
  have hC : C * (1 - (β : ℝ)) = reducedScore resources cost β a :=
    (eq_div_iff hn).1 rfl
  have he : D.bellman β v = v := by
    funext k
    have ha : a ∈ D.feasible k := by simp [D, model, hall k a]
    calc
      D.bellman β v k = D.objective β v k a := by
        apply D.bellman_eq_of_isMax β v k ha
        intro j _
        have hj := hmax j
        dsimp [D, v, model, consumption, FiniteDecisionProblem.objective, reducedScore] at hj ⊢
        linarith only [hj]
      _ = v k := by
        dsimp [D, v, model, consumption, FiniteDecisionProblem.objective, reducedScore] at hC ⊢
        linarith only [hC]
  exact (D.eq_valueFunction β hβ he).symm

/-- In a fully affordable linear-utility economy, the true welfare loss
from a single alternative followed by optimal continuation is exactly
the reduced-score gap. This is not a generic approximate bound. -/
theorem full_affordability_loss (resources cost : S → ℝ)
    (hmenu : ∀ k, ∃ j, cost j ≤ resources k)
    (hall : ∀ k j, cost j ≤ resources k) (β : ℝ≥0) (hβ : β < 1)
    (a : S) (hmax : ∀ j, reducedScore resources cost β j ≤ reducedScore resources cost β a)
    (k b : S) :
    let D := model resources cost id hmenu
    let V := D.valueFunction β hβ
    V k - D.objective β V k b =
      reducedScore resources cost β a - reducedScore resources cost β b := by
  let D := model resources cost id hmenu
  have hv := full_affordability_value resources cost hmenu hall β hβ a hmax
  have hn : 1 - (β : ℝ) ≠ 0 := (sub_pos.mpr (show (β : ℝ) < 1 from hβ)).ne'
  let C := reducedScore resources cost β a / (1 - (β : ℝ))
  have hC : C * (1 - (β : ℝ)) = reducedScore resources cost β a :=
    (eq_div_iff hn).1 rfl
  change D.valueFunction β hβ k - D.objective β (D.valueFunction β hβ) k b = _
  rw [show D.valueFunction β hβ = (fun k => resources k + C) from hv]
  dsimp [D, model, consumption, FiniteDecisionProblem.objective, reducedScore] at hC ⊢
  linarith only [hC]

end MathEconLibExamples.RamseySavings
