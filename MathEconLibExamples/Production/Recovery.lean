/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Production.RichPrices
public import MathEconLib.Production.CounterfactualProfit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rich and sparse price observations

Coordinatewise capacity sets illustrate recovery from all positive prices. Two
capacities agree at `(1,1)` and disagree at `(2,1)`, showing why sparse observations
leave counterfactual profits undetermined. The finite feasibility theorem constructs
an admissible technology for one such counterfactual.
-/

@[expose] public section

namespace MathEconLibExamples.Production.Recovery

open Set MathEconLib MathEconLib.Production MathEconLib.Production.RichPrices
open scoped BigOperators

/-- A free-disposal capacity technology. -/
def capacity (u : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := Iic u

/-- Every capacity technology meets the structural hypotheses for recovery. -/
theorem capacity_admissible (u : Fin 2 → ℝ) :
    (capacity u).Nonempty ∧ IsClosed (capacity u) ∧ Convex ℝ (capacity u) ∧
      IsLowerSet (capacity u) ∧ RecessionCondition (capacity u) :=
  ⟨⟨u, show u ≤ u from le_refl u⟩, isClosed_Iic, convex_Iic u, IsLowerSet.Iic u,
    recessionCondition_of_bddAbove bddAbove_Iic⟩

/-- Positive prices attain the value of the capacity vector. -/
theorem capacity_attains (u p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Firm.AttainsProfit (dotProductBilin ℝ ℝ p) (capacity u) (p ⬝ᵥ u) := by
  refine ⟨u, Firm.mem_profitMaximizers_iff.mpr ⟨show u ≤ u from le_refl u, ?_⟩, rfl⟩
  intro y hy
  change p ⬝ᵥ y ≤ p ⬝ᵥ u
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hp i)

/-- All positive prices satisfy the density form of richness. -/
theorem positive_rich :
    interior (closure (priceRays (positivePrices 2))) = positivePrices 2 := by
  apply (rich_iff (Subset.rfl)).2
  intro p hp
  exact subset_closure ⟨p, hp, 1, zero_lt_one, by simp⟩

/-- Applying rich-price recovery identifies each capacity technology exactly. -/
theorem rich_capacity_recovery (u : Fin 2 → ℝ) :
    capacity u = observedHull
      (fun p : positivePrices 2 => dotProductBilin ℝ ℝ p.val)
      (fun p => p.val ⬝ᵥ u) := by
  obtain ⟨hn, hc, hv, hf, hr⟩ := capacity_admissible u
  exact eq_observedHull_of_recession hn hc hv hf hr Subset.rfl positive_rich
    (fun p => capacity_attains u p.val (fun i => (p.property i).le))

/-- Sparse observations agree, while the counterfactual price distinguishes the sets. -/
theorem sparse_counterfactual_control :
    profit (capacity ![1, 0]) ![1, 1] = 1 ∧
    profit (capacity ![0, 1]) ![1, 1] = 1 ∧
    profit (capacity ![1, 0]) ![2, 1] = 2 ∧
    profit (capacity ![0, 1]) ![2, 1] = 1 := by
  have h (u p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
      profit (capacity u) p = p ⬝ᵥ u :=
    profit_eq_of_attainsProfit (capacity_attains u p hp)
  have h11 : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> norm_num
  have h21 : ∀ i : Fin 2, 0 ≤ (![2, 1] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> norm_num
  simp [h _ _ h11, h _ _ h21, dotProduct, Fin.sum_univ_two]

private theorem monotone_revenue (p : Fin 2 → ℝ) (hp : 0 ≤ p) :
    Monotone (dotProductBilin ℝ ℝ p) :=
  fun _ _ hxy ↦ dotProduct_le_dotProduct_of_nonneg_left hxy hp

/-- A single observed profit of one admits counterfactual profit two at `(2,1)`.
The named finite test supplies all structural properties of the witness technology. -/
theorem finite_counterfactual :
    ∃ Y : Set (Fin 2 → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧
      AttainsReports (fun _ : Unit => dotProductBilin ℝ ℝ ![1, 1]) (fun _ => 1) Y ∧
      ![1, 0] ∈ Firm.profitMaximizers (dotProductBilin ℝ ℝ ![2, 1]) Y ∧
      dotProductBilin ℝ ℝ ![2, 1] (![1, 0] : Fin 2 → ℝ) = 2 := by
  apply (exists_admissible_counterfactual_iff _ _ _ _ _
    (fun _ ↦ monotone_revenue ![1, 1] (by intro i; fin_cases i <;> norm_num))
    (monotone_revenue ![2, 1] (by intro i; fin_cases i <;> norm_num))).2
  refine ⟨?_, ?_, (fun _ => ![1, 0]), ⟨?_, ?_⟩, ?_⟩ <;>
    simp [dotProduct, Fin.sum_univ_two]

/-- A single observed profit of one at `(1,1)` permits every real profit at `(2,1)`. -/
theorem scalar_counterfactual (w : ℝ) :
    ∃ Y : Set (Fin 2 → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧
      AttainsReports (fun _ : Unit ↦ dotProductBilin ℝ ℝ ![1, 1]) (fun _ ↦ 1) Y ∧
      Firm.AttainsProfit (dotProductBilin ℝ ℝ ![2, 1]) Y w := by
  apply (exists_admissible_counterfactual_profit_iff _ _ _ w
    (fun _ ↦ monotone_revenue ![1, 1] (by intro i; fin_cases i <;> norm_num))
    (monotone_revenue ![2, 1] (by intro i; fin_cases i <;> norm_num))).2
  let z : Fin 2 → ℝ := ![w - 1, 2 - w]
  have hpz : dotProductBilin ℝ ℝ (![1, 1] : Fin 2 → ℝ) z = 1 := by
    simp [z, dotProduct, Fin.sum_univ_two]
    ring
  have hqz : dotProductBilin ℝ ℝ (![2, 1] : Fin 2 → ℝ) z = w := by
    simp [z, dotProduct, Fin.sum_univ_two]
    ring
  exact ⟨⟨z, fun _ ↦ hpz.le, hqz⟩, fun _ ↦ ⟨z, fun _ ↦ hpz.le, hpz, hqz.le⟩⟩

end MathEconLibExamples.Production.Recovery
