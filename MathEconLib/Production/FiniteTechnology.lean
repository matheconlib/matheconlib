/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Production.ProfitObservations
public import MathEconLib.Production.Recession

/-! # A production set reproducing finite profit observations

Intersect the observed profit half-spaces with coordinatewise upper bounds supplied by
the candidate netputs. The bounds preserve every candidate and control recession.

The equivalence below is the fixed-productivity statement of Proposition 1 in Victor H.
Aguiar, Nail Kashaev, and Roy Allen (2023), *Prices, Profits, Proxies, and Production*,
Journal of Econometrics 235, 666–693. [Journal article](https://doi.org/10.1016/j.jeconom.2022.06.007).
-/

@[expose] public noncomputable section

namespace MathEconLib.Production

open Set

variable {I D : Type*} [Finite I] [Nonempty I]

/-- At monotone linear prices, own-price attainment and cross-price inequalities yield
a nonempty closed convex free-disposal technology, bounded above in every coordinate,
whose profit maximizers include all the assigned netputs at their respective prices. -/
theorem exists_technology_of_finite_support [Finite D]
    (p : I → (D → ℝ) →ₗ[ℝ] ℝ) (π : I → ℝ) (y : I → D → ℝ)
    (hp : ∀ i, Monotone (p i)) (hown : ∀ i, p i (y i) = π i)
    (hcross : ∀ i j, p i (y j) ≤ π i) :
    ∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ ∀ i, y i ∈ Firm.profitMaximizers (p i) Y ∧ p i (y i) = π i := by
  let _ := Fintype.ofFinite D
  obtain ⟨u, hu⟩ := (finite_range y).bddAbove
  let Y : Set (D → ℝ) := Iic u ∩ observedHull p π
  have hmem (i : I) : y i ∈ Y :=
    ⟨hu (mem_range_self i), fun j ↦ hcross j i⟩
  refine ⟨Y, ⟨_, hmem (Classical.arbitrary I)⟩, ?_, ?_, ?_, ⟨u, fun z hz ↦ hz.1⟩, ?_⟩
  · exact isClosed_Iic.inter (isClosed_observedHull p π fun i ↦
      (p i).continuous_of_finiteDimensional)
  · exact (convex_Iic u).inter (convex_observedHull p π)
  · intro a b hab hb
    exact ⟨hab.trans hb.1, isLowerSet_observedHull p π hp hab hb.2⟩
  · intro i
    refine ⟨Firm.mem_profitMaximizers_iff.2 ⟨hmem i, ?_⟩, hown i⟩
    intro z hz
    rw [hown]
    exact hz.2 i

/-- At a fixed productivity, the finite candidate test characterizes rationalization by
a nonempty closed convex free-disposal technology with a coordinatewise upper bound. -/
theorem exists_admissibleTechnology_iff_candidateFits [Finite D]
    (p : I → (D → ℝ) →ₗ[ℝ] ℝ) (π : I → ℝ) (y : I → D → ℝ) (hp : ∀ i, Monotone (p i)) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ ∀ i, y i ∈ Firm.profitMaximizers (p i) Y ∧ p i (y i) = π i) ↔
      CandidateFits p π y := by
  constructor
  · rintro ⟨Y, _, _, _, _, _, h⟩
    exact (exists_rationalizingSet_iff_candidateFits p π y).1 ⟨Y, h⟩
  · rintro ⟨hown, hcross⟩
    exact exists_technology_of_finite_support p π y hp hown fun i j ↦ hcross j i

/-- Proposition 1 at a fixed productivity, using the production-set recession condition. -/
theorem exists_recessionTechnology_iff_candidateFits [Fintype D]
    (p : I → (D → ℝ) →ₗ[ℝ] ℝ) (π : I → ℝ) (y : I → D → ℝ) (hp : ∀ i, Monotone (p i)) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      RecessionCondition Y ∧ ∀ i, y i ∈ Firm.profitMaximizers (p i) Y ∧ p i (y i) = π i) ↔
      CandidateFits p π y := by
  constructor
  · rintro ⟨Y, _, _, _, _, _, h⟩
    exact (exists_rationalizingSet_iff_candidateFits p π y).1 ⟨Y, h⟩
  · intro h
    obtain ⟨Y, hn, hc, hv, hl, hb, hy⟩ :=
      (exists_admissibleTechnology_iff_candidateFits p π y hp).2 h
    exact ⟨Y, hn, hc, hv, hl, recessionCondition_of_bddAbove hb, hy⟩

end MathEconLib.Production
