/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-! Named full-type pins through the library umbrella. -/

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Production.RecoveryAPI

open MathEconLib MathEconLib.Production MathEconLib.Production.RichPrices
open Set
open scoped Topology

section ProfitObservations

variable {T E : Type*} [AddCommGroup E] [Module ℝ E]
variable (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ)

theorem pin_attainsReports_iff_subset_and_hits {Y : Set E} :
    AttainsReports p v Y ↔ Y ⊆ observedHull p v ∧ ∀ t, ∃ y ∈ Y, p t y = v t := by
  exact MathEconLib.Production.attainsReports_iff_subset_and_hits p v

theorem pin_exists_attainsReports_iff_exists_candidateFits :
    (∃ Y : Set E, AttainsReports p v Y) ↔ ∃ y : T → E, CandidateFits p v y := by
  exact MathEconLib.Production.exists_attainsReports_iff_exists_candidateFits p v

theorem pin_CandidateFits_profit_change_bounds {y : T → E} (h : CandidateFits p v y) (s t : T) :
    (p s - p t) (y t) ≤ v s - v t ∧ v s - v t ≤ (p s - p t) (y s) := by
  exact MathEconLib.Production.CandidateFits.profit_change_bounds p v h s t

end ProfitObservations

section Recovery

variable {T E : Type*} [AddCommGroup E] [Module ℝ E]
variable (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) {Y : Set E}

theorem pin_eq_observedHull_iff_of_upper_bounds (h : Y ⊆ observedHull p v) :
    Y = observedHull p v ↔ ∀ x ∉ Y, ∃ t, v t < p t x := by
  exact MathEconLib.Production.eq_observedHull_iff_of_upper_bounds p v h

theorem pin_eq_observedHull_iff_of_attainsReports (h : AttainsReports p v Y) :
    Y = observedHull p v ↔ ∀ x ∉ Y, ∃ t, v t < p t x := by
  exact MathEconLib.Production.eq_observedHull_iff_of_attainsReports p v h

variable [TopologicalSpace E]

theorem pin_eq_observedHull_validPriceBounds [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (hc : IsClosed Y) (hv : Convex ℝ Y) :
    Y = observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) := by
  exact MathEconLib.Production.eq_observedHull_validPriceBounds hc hv

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem pin_observedHull_validPriceBounds_eq_closure_convexHull (Y : Set E) :
    observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) =
      closure (convexHull ℝ Y) := by
  exact MathEconLib.Production.observedHull_validPriceBounds_eq_closure_convexHull Y

theorem pin_eq_observedHull_validPriceBounds_iff (Y : Set E) :
    Y = observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) ↔
      IsClosed Y ∧ Convex ℝ Y := by
  exact MathEconLib.Production.eq_observedHull_validPriceBounds_iff Y

end Recovery

section FiniteTechnology

variable {I D : Type*} [Finite I] [Nonempty I]

theorem pin_exists_admissible_technology_iff_candidateFits [Finite D]
    (p : I → (D → ℝ) →ₗ[ℝ] ℝ) (π : I → ℝ) (y : I → D → ℝ) (hp : ∀ i, Monotone (p i)) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ ∀ i, y i ∈ Firm.profitMaximizers (p i) Y ∧ p i (y i) = π i) ↔
      CandidateFits p π y := by
  exact MathEconLib.Production.exists_admissible_technology_iff_candidateFits p π y hp

theorem pin_exists_recession_technology_iff_candidateFits [Fintype D]
    (p : I → (D → ℝ) →ₗ[ℝ] ℝ) (π : I → ℝ) (y : I → D → ℝ) (hp : ∀ i, Monotone (p i)) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      RecessionCondition Y ∧ ∀ i, y i ∈ Firm.profitMaximizers (p i) Y ∧ p i (y i) = π i) ↔
      CandidateFits p π y := by
  exact MathEconLib.Production.exists_recession_technology_iff_candidateFits p π y hp

end FiniteTechnology

section CounterfactualProfit


theorem pin_exists_counterfactual_iff {T E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) (q : E →ₗ[ℝ] ℝ) (z : E) (w : ℝ) :
    (∃ Y : Set E, AttainsReports p v Y ∧ z ∈ Firm.profitMaximizers q Y ∧ q z = w) ↔
      q z = w ∧ (∀ t, p t z ≤ v t) ∧
        ∃ y : T → E, CandidateFits p v y ∧ ∀ t, q (y t) ≤ w := by
  exact MathEconLib.Production.exists_counterfactual_iff p v q z w

theorem pin_exists_admissible_counterfactual_iff {T D : Type*} [Finite T] [Finite D]
    (p : T → (D → ℝ) →ₗ[ℝ] ℝ) (v : T → ℝ) (q : (D → ℝ) →ₗ[ℝ] ℝ) (z : D → ℝ) (w : ℝ)
    (hp : ∀ t, Monotone (p t)) (hq : Monotone q) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ AttainsReports p v Y ∧ z ∈ Firm.profitMaximizers q Y ∧ q z = w) ↔
      q z = w ∧ (∀ t, p t z ≤ v t) ∧
        ∃ y : T → D → ℝ, CandidateFits p v y ∧ ∀ t, q (y t) ≤ w := by
  exact MathEconLib.Production.exists_admissible_counterfactual_iff p v q z w hp hq

theorem pin_exists_admissible_counterfactual_profit_iff {T D : Type*} [Finite T] [Finite D]
    (p : T → (D → ℝ) →ₗ[ℝ] ℝ) (v : T → ℝ) (q : (D → ℝ) →ₗ[ℝ] ℝ) (w : ℝ)
    (hp : ∀ t, Monotone (p t)) (hq : Monotone q) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ AttainsReports p v Y ∧ Firm.AttainsProfit q Y w) ↔
      (∃ z ∈ observedHull p v, q z = w) ∧
      ∀ t, ∃ y ∈ observedHull p v, p t y = v t ∧ q y ≤ w := by
  exact MathEconLib.Production.exists_admissible_counterfactual_profit_iff p v q w hp hq

end CounterfactualProfit

section RichPrices

variable {n : ℕ}

theorem pin_profit_eq_of_attainsProfit {Y : Set (Fin n → ℝ)} {p : Fin n → ℝ} {v : ℝ}
    (h : Firm.AttainsProfit (dotProductBilin ℝ ℝ p) Y v) : profit Y p = v := by
  exact MathEconLib.Production.RichPrices.profit_eq_of_attainsProfit h

theorem pin_attainsProfit_of_recession {Y : Set (Fin n → ℝ)} (hne : Y.Nonempty)
    (hc : IsClosed Y) (hr : RecessionCondition Y) {p : Fin n → ℝ}
    (hp : p ∈ positivePrices n) :
    Firm.AttainsProfit (dotProductBilin ℝ ℝ p) Y (profit Y p) := by
  exact MathEconLib.Production.RichPrices.attainsProfit_of_recession hne hc hr hp

theorem pin_rich_iff {P : Set (Fin n → ℝ)} (hP : P ⊆ positivePrices n) :
    interior (closure (priceRays P)) = positivePrices n ↔
      positivePrices n ⊆ closure (priceRays P) := by
  exact MathEconLib.Production.RichPrices.rich_iff hP

theorem pin_eq_observed_envelope {Y P : Set (Fin n → ℝ)} {π : (Fin n → ℝ) → ℝ}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (hfree : IsLowerSet Y) (hπ : IsProfit Y π) (hP : P ⊆ positivePrices n)
    (hrich : interior (closure (priceRays P)) = positivePrices n) :
    Y = {x | ∀ p ∈ P, p ⬝ᵥ x ≤ π p} := by
  exact MathEconLib.Production.RichPrices.eq_observed_envelope hne hclosed hconv hfree hπ hP hrich

theorem pin_eq_observedHull_of_recession {Y P : Set (Fin n → ℝ)} {v : P → ℝ}
    (hne : Y.Nonempty) (hc : IsClosed Y) (hconv : Convex ℝ Y) (hfree : IsLowerSet Y)
    (hr : RecessionCondition Y) (hP : P ⊆ positivePrices n)
    (hrich : interior (closure (priceRays P)) = positivePrices n)
    (hdata : AttainsReports (fun t : P => dotProductBilin ℝ ℝ t.val) v Y) :
    Y = observedHull (fun t : P => dotProductBilin ℝ ℝ t.val) v := by
  exact MathEconLib.Production.RichPrices.eq_observedHull_of_recession
    hne hc hconv hfree hr hP hrich hdata

end RichPrices

/-- The observation envelope expands to its bounds. -/
theorem pin_observedHull {T E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) :
    observedHull p v = {y | ∀ t, p t y ≤ v t} := rfl

/-- Attained reports expand through the firm interface. -/
theorem pin_AttainsReports {T E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) (Y : Set E) :
    AttainsReports p v Y ↔ ∀ t, Firm.AttainsProfit (p t) Y (v t) := Iff.rfl

end MathEconLibTest.Production.RecoveryAPI
