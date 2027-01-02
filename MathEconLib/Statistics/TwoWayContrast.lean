/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Weighted contrasts of two-way tables

A weighted sum of outcomes removes every nuisance component that the weights annihilate
(`sum_smul_eq_of_eq_zero`). This holds for any finite set of cells, and for any kind of component,
such as group-specific trends, covariate terms, or the lower-order terms of a triple difference.
Two-way contrasts are the case in which the component is additive in two labels.

The labels can be groups and dates, exporters and importers, or workers and firms. The names below
use groups and dates. Weights that sum to zero over dates within every group, and over groups at
every date, annihilate every additive table, and no other weights do.

In causal applications with groups and dates, additivity of mean untreated outcomes is parallel
trends. The 2×2 difference in differences, comparisons with already-treated groups, aggregated event
studies, synthetic difference in differences, and the two-way fixed effects coefficient all use
weights of this kind. They differ only in which cells receive weight, and with which sign. A
zero weight removes a cell, so the hypotheses concern the weighted cells only.

## Main definitions

* `IsTwoWayContrast`: weights with zero sum in every row and every column.

## Main statements

* `sum_smul_eq_of_eq_zero`: weights that annihilate a component of a table ignore it.
* `isTwoWayContrast_iff`: these are exactly the weights that annihilate all additive tables.
* `exists_add_iff`: a table is additive iff changes over time are equal across groups.

## References

* Andrew Goodman-Bacon (2021), *Difference-in-differences with variation in treatment timing*,
  Journal of Econometrics **225**(2), 254–277.
  [DOI: 10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014).
* Clément de Chaisemartin and Xavier D'Haultfœuille (2020), *Two-Way Fixed Effects Estimators with
  Heterogeneous Treatment Effects*, American Economic Review **110**(9), 2964–2996.
  [DOI: 10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169).
-/

@[expose] public section

namespace MathEconLib.Statistics

/-- Weights that annihilate `u` give a table and its remainder after removing `u` the same weighted
sum. Cells with zero weight are unrestricted. The component `u` can come from any linear space of
nuisance tables that the weights annihilate. -/
theorem sum_smul_eq_of_eq_zero {C E : Type*} [Fintype C] [AddCommGroup E] [Module ℝ E] {a : C → ℝ}
    {m u m' : C → E} (hu : ∑ c, a c • u c = 0) (h : ∀ c, a c ≠ 0 → m c = u c + m' c) :
    ∑ c, a c • m c = ∑ c, a c • m' c := by
  rw [← zero_add (∑ c, a c • m' c), ← hu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases eq_or_ne (a c) 0 with h0 | h0
  · simp [h0]
  · rw [h c h0, smul_add]

variable {G T E : Type*} [Fintype G] [Fintype T] [AddCommGroup E] [Module ℝ E]

/-- Weights on group-date cells that sum to zero over dates within each group and over groups at
each date. -/
structure IsTwoWayContrast (a : G → T → ℝ) : Prop where
  sum_date : ∀ g, ∑ t, a g t = 0
  sum_group : ∀ t, ∑ g, a g t = 0

/-- The product of a contrast across groups and a contrast across dates is a two-way contrast. -/
theorem isTwoWayContrast_mul {p : G → ℝ} {q : T → ℝ} (hp : ∑ g, p g = 0) (hq : ∑ t, q t = 0) :
    IsTwoWayContrast fun g t ↦ p g * q t where
  sum_date g := by rw [← Finset.mul_sum, hq, mul_zero]
  sum_group t := by rw [← Finset.sum_mul, hp, zero_mul]

/-- The weights of a 2×2 comparison of group `g` with group `c` between dates `b` and `t`. -/
theorem isTwoWayContrast_single [DecidableEq G] [DecidableEq T] (g c : G) (b t : T) :
    IsTwoWayContrast fun g' t' ↦ ((Pi.single g 1 - Pi.single c 1 : G → ℝ) g') *
      ((Pi.single t 1 - Pi.single b 1 : T → ℝ) t') :=
  isTwoWayContrast_mul (by simp [Pi.single_apply]) (by simp [Pi.single_apply])

/-- A table is a group component plus a date component iff changes between any two dates are equal
across groups. -/
theorem exists_add_iff {G T E : Type*} [AddCommGroup E] {m : G → T → E} :
    (∃ (u : G → E) (v : T → E), ∀ g t, m g t = u g + v t) ↔
      ∀ g c b t, m g t - m g b = m c t - m c b := by
  constructor
  · rintro ⟨u, v, h⟩ g c b t
    simp only [h, add_sub_add_left_eq_sub]
  · intro h
    rcases isEmpty_or_nonempty G with _ | ⟨⟨c⟩⟩
    · exact ⟨0, 0, fun g ↦ isEmptyElim g⟩
    rcases isEmpty_or_nonempty T with _ | ⟨⟨b⟩⟩
    · exact ⟨0, 0, fun _ t ↦ isEmptyElim t⟩
    exact ⟨fun g ↦ m g b, fun t ↦ m c t - m c b, fun g t ↦ by
      change _ = m g b + (m c t - m c b)
      rw [← h g c b t]; abel⟩

namespace IsTwoWayContrast

variable {a : G → T → ℝ} (ha : IsTwoWayContrast a)

include ha

/-- A two-way contrast annihilates group components and date components. -/
theorem sum_smul_add_eq_zero (u : G → E) (v : T → E) :
    ∑ g, ∑ t, a g t • (u g + v t) = 0 := by
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha.sum_date, zero_smul, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ha.sum_group, zero_smul, Finset.sum_const_zero]

/-- Adding group and date components to a table does not change its two-way contrast. -/
theorem sum_smul_congr {m m' : G → T → E} (u : G → E) (v : T → E)
    (h : ∀ g t, a g t ≠ 0 → m g t = u g + v t + m' g t) :
    ∑ g, ∑ t, a g t • m g t = ∑ g, ∑ t, a g t • m' g t := by
  have hu := ha.sum_smul_add_eq_zero u v
  rw [← Fintype.sum_prod_type'] at hu ⊢
  rw [← Fintype.sum_prod_type']
  exact sum_smul_eq_of_eq_zero (a := fun c : G × T ↦ a c.1 c.2) hu fun c ↦ h c.1 c.2

end IsTwoWayContrast

/-- The weights that annihilate every additive table are exactly the two-way contrasts. Hence no
other weights remove all group and date components. -/
theorem isTwoWayContrast_iff {a : G → T → ℝ} : IsTwoWayContrast a ↔
    ∀ (u : G → ℝ) (v : T → ℝ), ∑ g, ∑ t, a g t * (u g + v t) = 0 := by
  classical
  refine ⟨fun h u v ↦ h.sum_smul_add_eq_zero u v, fun h ↦ ⟨fun g ↦ ?_, fun t ↦ ?_⟩⟩
  · have := h (Pi.single g 1) 0
    simpa [Pi.single_apply, ← Finset.sum_mul] using this
  · have := h 0 (Pi.single t 1)
    simpa [Pi.single_apply] using this

end MathEconLib.Statistics
