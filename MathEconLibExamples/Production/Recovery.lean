/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Production.RichPrices
public import MathEconLib.Production.CounterfactualProfit
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Rich and sparse price observations

Coordinatewise capacity sets illustrate recovery from all strictly positive prices
and from the closed two-good price simplex. Two capacities agree at `(1,1)` and
disagree at `(2,1)`, showing why sparse observations leave counterfactual profits
undetermined. The finite feasibility theorem constructs an admissible technology
for one such counterfactual.
-/

@[expose] public section

namespace MathEconLibExamples.Production.Recovery

open Set MathEconLib MathEconLib.Production MathEconLib.Production.RichPrices
open scoped BigOperators

local notation "priceSimplex" =>
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦
    (Convexity.StdSimplex.weights p : Fin 2 → ℝ))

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

/-- The normalized price set is closed and includes the prices that value only one good. -/
theorem price_simplex_closed_and_contains_endpoints :
    IsClosed priceSimplex ∧
      (![1, 0] : Fin 2 → ℝ) ∈ priceSimplex ∧
      (![0, 1] : Fin 2 → ℝ) ∈ priceSimplex := by
  refine ⟨?_, ?_⟩
  · exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin 2)).isClosed_range
  · simp [Convexity.StdSimplex.range_toFun_comp_weights, Fin.forall_fin_two, Fin.sum_univ_two]

/-- Attained profits on the whole normalized price simplex recover each capacity technology. -/
theorem closed_simplex_capacity_recovery (u : Fin 2 → ℝ) :
    capacity u = observedHull
      (fun p : priceSimplex ↦ dotProductBilin ℝ ℝ p.val)
      (fun p ↦ p.val ⬝ᵥ u) := by
  obtain ⟨hn, hc, hv, hf, hr⟩ := capacity_admissible u
  apply eq_observedHull_of_dense_positive_rays hn hc hv hf hr
  · intro p hp
    let total := ∑ i, p i
    have htotal : 0 < total := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
    have hnorm : total⁻¹ • p ∈ priceSimplex := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      refine ⟨mem_iInter.2 (fun i ↦ mul_nonneg (inv_nonneg.mpr htotal.le) (hp i).le), ?_⟩
      change (∑ i, total⁻¹ * p i) = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ htotal.ne'
    exact subset_closure ⟨total⁻¹ • p, hnorm, total, htotal, by
      rw [smul_smul, mul_inv_cancel₀ htotal.ne', one_smul]⟩
  · rintro ⟨_, p, rfl⟩
    exact capacity_attains u p.weights p.weights_nonneg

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

/-- A single observed profit of one admits counterfactual profit two at `(2,1)`.
The named finite test supplies all structural properties of the witness technology. -/
theorem finite_counterfactual :
    ∃ Y : Set (Fin 2 → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧
      AttainsReports (fun _ : Unit => dotProductBilin ℝ ℝ ![1, 1]) (fun _ => 1) Y ∧
      ![1, 0] ∈ Firm.profitMaximizers (dotProductBilin ℝ ℝ ![2, 1]) Y ∧
      dotProductBilin ℝ ℝ ![2, 1] (![1, 0] : Fin 2 → ℝ) = 2 := by
  have hm (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
      Monotone (dotProductBilin ℝ ℝ p) := by
    intro x y hxy
    change p ⬝ᵥ x ≤ p ⬝ᵥ y
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hp i)
  apply (exists_admissible_counterfactual_iff _ _ _ _ _
    (fun _ => hm ![1, 1] (by intro i; fin_cases i <;> norm_num))
    (hm ![2, 1] (by intro i; fin_cases i <;> norm_num))).2
  refine ⟨?_, ?_, (fun _ => ![1, 0]), ⟨?_, ?_⟩, ?_⟩ <;>
    simp [dotProduct, Fin.sum_univ_two]

end MathEconLibExamples.Production.Recovery
