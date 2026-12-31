/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Probability.FinDist.Measure
import MathEconLib.Statistics.RandomizationTest
import Mathlib.GroupTheory.GroupAction.DomAct.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Checks for tail p-values and randomization tests

These checks pin the main statements, show that the bound can be attained and that measurability
cannot simply be dropped for randomization tests, apply the tail bound to a known assignment law,
and derive a permutation test for an i.i.d. sample.
-/

-- This module only contains `example`s and private lemmas, which are never public.
set_option linter.privateModule false

open MeasureTheory Set MathEconLib.Statistics
open scoped ENNReal DomMulAct

namespace MathEconLibTest.Statistics.RandomizationTest

/-! ### Signature pins -/

example {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ) (α : ℝ≥0∞) :
    μ {x | μ {y | T x ≤ T y} ≤ α} ≤ α :=
  measure_tail_le μ T α

example {Y G : Type*} [MeasurableSpace Y] [Group G] [Finite G] [MulAction G Y]
    [MeasurableConstSMul G Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Y μ] {T : Y → ℝ} (hT : Measurable T) (α : ℝ≥0∞) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α :=
  measure_card_orbit_tail_le μ hT α

example {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Group G] [Finite G]
    [MulAction G Y] [MeasurableConstSMul G Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {r : X → Y} (hr : Measurable r) [SMulInvariantMeasure G Y (μ.map r)] {T : Y → ℝ}
    (hT : Measurable T) (α : ℝ≥0∞) :
    μ {x | (Nat.card {g : G // T (r x) ≤ T (g • r x)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α :=
  measure_card_orbit_tail_comp_le μ hr hT α

example {Y G : Type*} [MeasurableSpace Y] [Group G] [Finite G] [MulAction G Y]
    [MeasurableConstSMul G Y] (μ ν : Measure Y) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {T : Y → ℝ} (hT : Measurable T) (α : ℝ≥0∞) {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → μ A ≤ ν A + δ) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α + δ :=
  measure_card_orbit_tail_le_add μ ν hT α h

example {Y G : Type*} [MeasurableSpace Y] [Group G] [Fintype G] [MulAction G Y]
    [MeasurableConstSMul G Y] (μ : Measure Y) [IsProbabilityMeasure μ] {T : Y → ℝ}
    (hT : Measurable T) (α : ℝ≥0∞) {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A →
      μ A ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, μ ((g • ·) ⁻¹' A) + δ) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α + δ :=
  measure_card_orbit_tail_le_add_of_average μ hT α h

/-! ### The bound is attained -/

/-- For a fair coin and the statistic that counts heads, the p-value is at most one half exactly
when the coin shows heads, which has probability one half. -/
example :
    let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let T : Bool → ℝ := fun b ↦ if b then 1 else 0
    μ {x | μ {y | T x ≤ T y} ≤ 2⁻¹} = 2⁻¹ := by
  intro μ T
  have ht : μ {y | T true ≤ T y} = 2⁻¹ := by simp [μ, T, indicator]
  have hf : μ {y | T false ≤ T y} = 1 := by
    simp [μ, T, indicator, ENNReal.inv_two_add_inv_two]
  have : {x | μ {y | T x ≤ T y} ≤ 2⁻¹} = {true} := by
    ext b
    cases b
    · simp [hf]
    · simp [ht]
  rw [this]
  simp [μ, indicator]

/-! ### Measurability cannot simply be dropped for randomization tests -/

/-- Give a coin the trivial sigma-algebra, so that every law is invariant under swapping the sides.
The statistic that counts heads is not measurable. The randomization test at level one half rejects
exactly at heads, an event of outer probability one. -/
example :
    let _ : MeasurableSpace Bool := ⊥
    let μ : Measure Bool := Measure.dirac true
    let T : Bool → ℝ := fun b ↦ if b then 1 else 0
    MeasurableConstSMul (Equiv.Perm Bool) Bool ∧ SMulInvariantMeasure (Equiv.Perm Bool) Bool μ ∧
      μ {b | (Nat.card {g : Equiv.Perm Bool // T b ≤ T (g • b)} : ℝ≥0∞) ≤
        2⁻¹ * Nat.card (Equiv.Perm Bool)} = 1 := by
  intro _ μ T
  have hG : Nat.card (Equiv.Perm Bool) = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have ht : Nat.card {g : Equiv.Perm Bool // T true ≤ T (g • true)} = 1 := by
    have h (g : Equiv.Perm Bool) : T true ≤ T (g • true) ↔ g true = true := by
      cases hg : g true <;> simp [T, Equiv.Perm.smul_def, hg]
    simp only [h, Nat.card_eq_fintype_card]
    decide
  refine ⟨⟨fun g s hs ↦ ?_⟩, ⟨fun g s hs ↦ ?_⟩, le_antisymm prob_le_one ?_⟩
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;>
      simp only [preimage_empty, preimage_univ, MeasurableSet.empty, MeasurableSet.univ]
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;>
      simp only [preimage_empty, preimage_univ]
  · refine le_of_eq_of_le ?_ Measure.le_dirac_apply
    rw [indicator_of_mem]
    · rfl
    · rw [mem_ofPred_eq, ht, hG]
      simp [ENNReal.inv_mul_cancel]

/-! ### A known assignment law -/

open MathEconLib.Probability in
/-- Any finite assignment law and any statistic of the assignment. -/
example {A : Type*} [Fintype A] [MeasurableSpace A] (p : FinDist A) (T : A → ℝ) (α : ℝ≥0∞) :
    p.toMeasure {a | p.toMeasure {b | T a ≤ T b} ≤ α} ≤ α :=
  measure_tail_le p.toMeasure T α

/-! ### Permutation tests -/

variable {I : Type*} [Fintype I]

private instance : MeasurableConstSMul (Equiv.Perm I)ᵈᵐᵃ (I → ℝ) :=
  ⟨fun g ↦ measurable_pi_iff.mpr fun j ↦ by
    simpa only [DomMulAct.smul_apply] using measurable_pi_apply _⟩

omit [Fintype I] in
private theorem finite_perm [Finite I] : Finite (Equiv.Perm I)ᵈᵐᵃ :=
  .of_equiv _ DomMulAct.mk

private instance (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    SMulInvariantMeasure (Equiv.Perm I)ᵈᵐᵃ (I → ℝ) (Measure.pi fun _ ↦ ν) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have h : MeasurePreserving (fun y : I → ℝ ↦ g • y) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν) :=
    measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν) (DomMulAct.mk.symm g).symm
      (MeasurableEquiv.refl ℝ) fun _ ↦ .id ν
  exact h.measure_preimage hs.nullMeasurableSet

/-- With an i.i.d. sample from any law, the permutation p-value of any measurable statistic, such
as a difference in means between two groups, is valid. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν] {T : (I → ℝ) → ℝ}
    (hT : Measurable T) (α : ℝ≥0∞) :
    Measure.pi (fun _ : I ↦ ν) {y | (Nat.card {g : (Equiv.Perm I)ᵈᵐᵃ // T y ≤ T (g • y)} : ℝ≥0∞) ≤
      α * Nat.card (Equiv.Perm I)ᵈᵐᵃ} ≤ α :=
  have := finite_perm (I := I)
  measure_card_orbit_tail_le _ hT α

end MathEconLibTest.Statistics.RandomizationTest
