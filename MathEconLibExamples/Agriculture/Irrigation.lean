/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irrigation under a water limit

Water is divisible and field needs are known. We assume a quadratic loss in unmet need,
with no pumping costs or interactions between fields. The clipped variables are deficits.
The water limit is an inequality, so the comparison also covers unused water.
All figures are illustrative, with quantities in acre-feet and losses in arbitrary units.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Irrigation

open QuadraticKnapsack

variable {ι : Type*} [Fintype ι]

/-- Water cannot exceed either individual field needs or the farm's total supply. -/
def Feasible (c : ι → ℝ) (B : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ c i) ∧ ∑ i, x i ≤ B

/-- Deliver the part of each field's requirement left after allocating the shortage. -/
def water (η c : ι → ℝ) (μ : ℝ) : ι → ℝ := c - clipped η c μ

/-- For arbitrary nonnegative deliveries, extra water use earns a credit of twice the
multiplier per unit. The comparison works across different total supplies. -/
theorem loss_bound {η c y : ι → ℝ} (hη : ∀ i, 0 < η i) (hy : ∀ i, 0 ≤ y i) (μ : ℝ) :
    cost η (y - water η c μ) + 2 * μ * (∑ i, water η c μ i - ∑ i, y i) ≤
      cost η (c - y) - cost η (c - water η c μ) := by
  unfold cost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := multiplier_term_nonneg (μ := μ) (hη i) (sub_le_self (c i) (hy i))
  simp only [water, Pi.sub_apply, clipped_apply]
  linarith only [h]

/-- The rule uses exactly the smaller of supply and total need. -/
theorem water_feasible {η c : ι → ℝ} {B μ : ℝ} (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i)
    (hμ : 0 ≤ μ) (hs : ∑ i, clipped η c μ i = max 0 ((∑ i, c i) - B)) :
    Feasible c B (water η c μ) ∧ ∑ i, water η c μ i = min B (∑ i, c i) := by
  have ht : ∑ i, water η c μ i = min B (∑ i, c i) := by
    simp only [water, Pi.sub_apply, Finset.sum_sub_distrib, hs]
    rcases le_total B (∑ i, c i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  exact ⟨⟨fun i => sub_nonneg.mpr (clipped_le_cap η c μ i),
    fun i => sub_le_self _ (clipped_nonneg hη hc hμ i), ht.le.trans (min_le_left _ _)⟩, ht⟩

/-- Every other feasible delivery incurs strictly greater loss, even with surplus supply. -/
theorem strict_loss {η c y : ι → ℝ} {B μ : ℝ} (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i)
    (hμ : 0 ≤ μ) (hs : ∑ i, clipped η c μ i = max 0 ((∑ i, c i) - B))
    (hy : Feasible c B y) (hne : y ≠ water η c μ) :
    cost η (c - water η c μ) < cost η (c - y) := by
  have ht := (water_feasible hη hc hμ hs).2
  have hu : ∑ i, y i ≤ ∑ i, water η c μ i := by
    rw [ht]
    exact le_min hy.2.2 (Finset.sum_le_sum fun i _ => hy.2.1 i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < cost η (y - water η c μ) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hη j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hη i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  exact sub_pos.mp (lt_of_lt_of_le (add_pos_of_pos_of_nonneg hp
    (mul_nonneg (mul_nonneg (by norm_num) hμ) (sub_nonneg.mpr hu))) (loss_bound hη hy.1 μ))

/-- Every nonnegative supply admits a unique loss-minimizing plan. -/
theorem existsUnique_plan {η c : ι → ℝ} {B : ℝ} (hη : ∀ i, 0 < η i)
    (hc : ∀ i, 0 ≤ c i) (hB : 0 ≤ B) :
    ∃! x, Feasible c B x ∧ ∀ y, Feasible c B y → cost η (c - x) ≤ cost η (c - y) := by
  obtain ⟨μ, hm, hs⟩ := exists_multiplier hη hc (le_max_left 0 ((∑ i, c i) - B))
    (max_le (Finset.sum_nonneg fun i _ => hc i) (sub_le_self _ hB))
  have hf := (water_feasible hη hc hm hs).1
  refine ⟨water η c μ, ⟨hf, fun y hy => ?_⟩, fun y hy => ?_⟩
  · by_cases he : y = water η c μ
    · exact he ▸ le_rfl
    exact (strict_loss hη hc hm hs hy he).le
  · exact by_contra fun h => (strict_loss hη hc hm hs hy.1 h).not_ge (hy.2 _ hf)

/-- Loss coefficients for the three fields. -/
def weights : Fin 3 → ℝ := ![1, 2, 4]

/-- Acre-feet required for full irrigation. -/
def needs : Fin 3 → ℝ := ![2, 6, 6]

private theorem weights_pos : ∀ i, 0 < weights i := by
  intro i
  fin_cases i <;> norm_num [weights]

private theorem needs_nonneg : ∀ i, 0 ≤ needs i := by
  intro i
  fin_cases i <;> norm_num [needs]

private theorem six_water : water weights needs 8 = ![0, 2, 4] := by
  funext i
  fin_cases i <;> norm_num [water, clipped_apply, weights, needs, min_def]

/-- The first field receives no water. The equal split is feasible but loses 44 more. -/
theorem six_acre_feet :
    Feasible needs 6 ![0, 2, 4] ∧
    (∀ y, Feasible needs 6 y → y ≠ ![0, 2, 4] → 52 < cost weights (needs - y)) ∧
    cost weights (needs - ![0, 2, 4]) = 52 ∧
    Feasible needs 6 ![2, 2, 2] ∧ cost weights (needs - ![2, 2, 2]) = 96 := by
  have hs : ∑ i, clipped weights needs 8 i = max 0 ((∑ i, needs i) - 6) := by
    norm_num [Fin.sum_univ_three, clipped_apply, weights, needs, min_def, max_def]
  have hf := (water_feasible weights_pos needs_nonneg (by norm_num) hs).1
  have hcost : cost weights (needs - ![0, 2, 4]) = 52 := by
    norm_num [cost, Fin.sum_univ_three, weights, needs]
  rw [six_water] at hf
  refine ⟨hf, ?_, hcost, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy hne
    have h := strict_loss (y := y) weights_pos needs_nonneg (by norm_num) hs hy
    rw [six_water, hcost] at h
    exact h hne
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num [needs]
  · norm_num [Fin.sum_univ_three]
  · norm_num [cost, Fin.sum_univ_three, weights, needs]

/-- One more acre-foot can save at most 16 loss units, even after reallocating all water. -/
theorem seventh_unit_bound {y : Fin 3 → ℝ} (hy : Feasible needs 7 y) :
    52 - cost weights (needs - y) ≤ 16 := by
  have h := loss_bound (c := needs) weights_pos hy.1 8
  have hp : 0 ≤ cost weights (y - water weights needs 8) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weights_pos i).le (sq_nonneg _)
  have ht : ∑ i, water weights needs 8 i = 6 := by
    rw [six_water]
    norm_num [Fin.sum_univ_three]
  rw [ht] at h
  have hv := six_acre_feet.2.2.1
  rw [← six_water] at hv
  linarith only [h, hp, hv, hy.2.2]

/-- Re-optimizing at seven acre-feet saves exactly 44/3, strictly below the bound. -/
theorem seventh_unit_value :
    ∃ x, Feasible needs 7 x ∧ 52 - cost weights (needs - x) = 44 / 3 ∧
      ∀ y, Feasible needs 7 y → y ≠ x → cost weights (needs - x) < cost weights (needs - y) := by
  have hs : ∑ i, clipped weights needs (20 / 3) i = max 0 ((∑ i, needs i) - 7) := by
    norm_num [Fin.sum_univ_three, clipped_apply, weights, needs, min_def, max_def]
  refine ⟨_, (water_feasible weights_pos needs_nonneg (by norm_num) hs).1, ?_,
    fun _ hy hne => strict_loss weights_pos needs_nonneg (by norm_num) hs hy hne⟩
  norm_num [cost, Fin.sum_univ_three, water, clipped_apply, weights, needs, min_def]

end MathEconLib.Examples.Irrigation
