/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.Firm
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Production sets from observed prices and profits

The halfspaces give the largest set compatible with the reported upper bounds.
It rationalizes the reported profits exactly when each observed face is attained.
Aguiar, Kashaev and Allen (2023), *Prices, Profits, Proxies, and Production*, Theorem 3(i–ii)
and Proposition 1, take profit values as identified conditional on a productivity type.
The algebra here also applies to infinite index sets and signed linear prices.
[Journal of Econometrics](https://doi.org/10.1016/j.jeconom.2022.06.007).
-/

@[expose] public section

namespace MathEconLib.Production

variable {T E : Type*} [AddCommGroup E] [Module ℝ E]
variable (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ)

/-- Netputs respecting every observed upper bound on profit. -/
def observedHull : Set E := {y | ∀ t, p t y ≤ v t}

/-- A single production set realizes all reported profits as attained maxima. -/
def AttainsReports (Y : Set E) : Prop :=
  ∀ t, Firm.AttainsProfit (p t) Y (v t)

/-- Own-observation equalities and all cross-observation profit bounds for proposed netputs. -/
def CandidateFits (y : T → E) : Prop :=
  (∀ t, p t (y t) = v t) ∧ ∀ s t, p t (y s) ≤ v t

/-- Observed changes in profit bound the value of the price change at both chosen netputs.
This finite-difference bound allows ties at either price. -/
theorem CandidateFits.profitChangeBounds {y : T → E} (h : CandidateFits p v y) (s t : T) :
    (p s - p t) (y t) ≤ v s - v t ∧ v s - v t ≤ (p s - p t) (y s) := by
  have hm (i : T) : y i ∈ Firm.profitMaximizers (p i) (Set.range y) := by
    refine Firm.mem_profitMaximizers_iff.2 ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (h.2 j i).trans_eq (h.1 i).symm
  simpa only [h.1] using Firm.priceChange_bounds (hm t) (hm s)

/-- Every rationalizing technology is contained in the halfspace envelope. -/
theorem subset_observedHull_of_attainsReports {Y : Set E} (h : AttainsReports p v Y) :
    Y ⊆ observedHull p v := by
  exact fun _ hx t ↦ (h t).le hx

/-- For a rationalizing production set, the supply correspondence is its observed face. -/
theorem mem_profitMaximizers_iff_of_attainsReports {Y : Set E} (h : AttainsReports p v Y)
    {t : T} {y : E} :
    y ∈ Firm.profitMaximizers (p t) Y ↔ y ∈ Y ∧ p t y = v t :=
  (h t).mem_profitMaximizers_iff

/-- A production set rationalizes reports exactly when it respects all profit bounds
and meets each supporting hyperplane. -/
theorem attainsReports_iff_subset_and_hits {Y : Set E} :
    AttainsReports p v Y ↔ Y ⊆ observedHull p v ∧ ∀ t, ∃ y ∈ Y, p t y = v t := by
  constructor
  · intro h
    refine ⟨subset_observedHull_of_attainsReports p v h, fun t ↦ ?_⟩
    obtain ⟨y, hy, he⟩ := h t
    exact ⟨y, (Firm.mem_profitMaximizers_iff.1 hy).1, he⟩
  · rintro ⟨hY, h⟩ t
    obtain ⟨y, hy, he⟩ := h t
    exact ⟨y, Firm.mem_profitMaximizers_iff.2
      ⟨hy, fun _ hx ↦ (hY hx t).trans_eq he.symm⟩, he⟩

/-- A netput on the observed supporting face maximizes profit at its price. -/
theorem mem_profitMaximizers_observedHull_of_eq {t : T} {y : E}
    (hy : y ∈ observedHull p v) (he : p t y = v t) :
    y ∈ Firm.profitMaximizers (p t) (observedHull p v) :=
  Firm.mem_profitMaximizers_iff.2 ⟨hy, fun _ hx ↦ (hx t).trans_eq he.symm⟩

/-- A candidate rationalization exists exactly when own and cross profit tests hold. -/
theorem exists_rationalizingSet_iff_candidateFits (y : T → E) :
    (∃ Y : Set E, ∀ t, y t ∈ Firm.profitMaximizers (p t) Y ∧ p t (y t) = v t) ↔
      CandidateFits p v y := by
  constructor
  · rintro ⟨Y, h⟩
    refine ⟨fun t ↦ (h t).2, fun s t ↦ ?_⟩
    exact ((Firm.mem_profitMaximizers_iff.1 (h t).1).2
      (Firm.mem_profitMaximizers_iff.1 (h s).1).1).trans_eq (h t).2
  · rintro ⟨he, hb⟩
    exact ⟨observedHull p v, fun t ↦
      ⟨mem_profitMaximizers_observedHull_of_eq p v (hb t) (he t), he t⟩⟩

/-- With unobserved netputs, reports admit a rationalization exactly when the system
of own-profit equalities and cross-profit inequalities admits candidate netputs. -/
theorem exists_attainsReports_iff_exists_candidateFits :
    (∃ Y : Set E, AttainsReports p v Y) ↔ ∃ y : T → E, CandidateFits p v y := by
  constructor
  · rintro ⟨Y, h⟩
    choose y hy he using h
    exact ⟨y, (exists_rationalizingSet_iff_candidateFits p v y).1
      ⟨Y, fun t ↦ ⟨hy t, he t⟩⟩⟩
  · rintro ⟨y, h⟩
    obtain ⟨Y, hY⟩ := (exists_rationalizingSet_iff_candidateFits p v y).2 h
    exact ⟨Y, fun t ↦ ⟨y t, (hY t).1, (hY t).2⟩⟩

/-- The envelope attains all reports exactly when each supporting face has a witness. -/
theorem attainsReports_observedHull_iff :
    AttainsReports p v (observedHull p v) ↔
      ∀ t, ∃ y ∈ observedHull p v, p t y = v t := by
  constructor
  · intro h t
    obtain ⟨y, hy, he⟩ := h t
    exact ⟨y, (Firm.mem_profitMaximizers_iff.1 hy).1, he⟩
  · intro h t
    obtain ⟨y, hy, he⟩ := h t
    exact ⟨y, mem_profitMaximizers_observedHull_of_eq p v hy he, he⟩

/-- If reports admit any rationalization, their largest compatible set rationalizes them. -/
theorem attainsReports_observedHull_of_attainsReports {Y : Set E} (h : AttainsReports p v Y) :
    AttainsReports p v (observedHull p v) := by
  apply (attainsReports_observedHull_iff p v).2
  intro t
  obtain ⟨y, hy, he⟩ := h t
  exact ⟨y, subset_observedHull_of_attainsReports p v h (Firm.mem_profitMaximizers_iff.1 hy).1, he⟩

private theorem observedHull_eq_iInter :
    observedHull p v = ⋂ t, {y : E | p t y ≤ v t} := by
  ext y
  simp [observedHull]

/-- Linear profit bounds define a convex production envelope. -/
theorem convex_observedHull : Convex ℝ (observedHull p v) := by
  rw [observedHull_eq_iInter]
  exact convex_iInter fun t ↦ convex_halfSpace_le (p t).isLinear (v t)

/-- Continuous prices define a closed envelope. -/
theorem isClosed_observedHull [TopologicalSpace E] (hp : ∀ t, Continuous (p t)) :
    IsClosed (observedHull p v) := by
  rw [observedHull_eq_iInter]
  exact isClosed_iInter fun t ↦ isClosed_le (hp t) continuous_const

/-- Monotone prices ensure free disposal in the netput order. -/
theorem isLowerSet_observedHull [Preorder E] (hp : ∀ t, Monotone (p t)) :
    IsLowerSet (observedHull p v) := by
  intro y x hxy hy t
  exact ((hp t) hxy).trans (hy t)

end MathEconLib.Production
