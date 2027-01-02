/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.Typeclasses
import Mathlib.Tactic.FinCases

/-!
# Per-bidder atomlessness

A uniform first bidder and a constant second bidder fail `Auction.HasAtomlessTypes`.
Replacing the constant value with a uniform value on a shifted interval satisfies the class
with distinct marginal distributions.
-/

public noncomputable section

open MathEconLib MeasureTheory ProbabilityTheory Set

namespace MathEconLibTest.AtomlessTypes

abbrev State := Ioc (0 : ℝ) 1

local instance : MeasureSpace State := Measure.Subtype.measureSpace

local instance : IsProbabilityMeasure (volume : Measure State) where
  measure_univ := by
    change Measure.comap (Subtype.val : State → ℝ) volume univ = 1
    rw [comap_subtype_coe_apply measurableSet_Ioc, Set.image_univ, Subtype.range_coe]
    simp

local instance : NullSingletonClass (volume : Measure State) where
  measure_singleton ω := by
    change Measure.comap (Subtype.val : State → ℝ) volume {ω} = 0
    rw [comap_subtype_coe_apply measurableSet_Ioc]
    simp

private theorem atomless_map {f : State → ℝ} (hf : Measurable f) (hinj : Function.Injective f) :
    NullSingletonClass (Measure.map f volume) where
  measure_singleton x := by
    rw [Measure.map_apply hf (measurableSet_singleton x)]
    exact ((countable_singleton x).preimage hinj).measure_zero volume

private def auction (secondValue : State → ℝ) (h : Measurable secondValue) : Auction State 2 where
  rules.outcome := fun _ _ ↦ 0
  rules.transfer := fun _ _ ↦ 0
  outcome_measurable := fun _ ↦ measurable_const
  θmin := fun _ ↦ 0
  θmax := fun _ ↦ 2
  θ i ω := if i = 0 then ω.val else secondValue ω
  θ_measurable i := by
    by_cases hi : i = 0
    · simpa [hi] using (measurable_subtype_coe : Measurable (Subtype.val : State → ℝ))
    · simpa [hi] using h

/-- Bidder zero is uniform on `(0, 1]` and bidder one always has value one. -/
def uniformAndConstant : Auction State 2 := auction (fun _ ↦ 1) measurable_const

/-- Every singleton is null for bidder zero, as the former class required. -/
theorem uniformAndConstant_first_atomless :
    NullSingletonClass (Measure.map (uniformAndConstant.θ 0) volume) := by
  change NullSingletonClass (Measure.map (Subtype.val : State → ℝ) volume)
  exact atomless_map measurable_subtype_coe Subtype.val_injective

/-- The marginal of bidder one has a unit atom, so the auction fails the per-bidder class. -/
theorem uniformAndConstant_not_atomless : ¬ uniformAndConstant.HasAtomlessTypes := by
  intro h
  let := h.θ_noAtoms 1
  have hnull : (Measure.map (uniformAndConstant.θ 1) volume) {(1 : ℝ)} = 0 := measure_singleton _
  simp [uniformAndConstant, auction] at hnull

private def shiftedValue (ω : State) : ℝ := ω.val + 1

private theorem measurable_shiftedValue : Measurable shiftedValue :=
  measurable_subtype_coe.add_const 1

/-- Bidder zero is uniform on `(0, 1]` and bidder one is uniform on `(1, 2]`. -/
def differentUniforms : Auction State 2 := auction shiftedValue measurable_shiftedValue

/-- Uniform values on `(0, 1]` and `(1, 2]` both have atomless laws. -/
theorem differentUniforms_atomless : differentUniforms.HasAtomlessTypes where
  θ_noAtoms i := by
    refine atomless_map (differentUniforms.θ_measurable i) ?_
    intro ω ω' h
    apply Subtype.ext
    fin_cases i <;> simpa [differentUniforms, auction, shiftedValue] using h

/-- Bidder zero has no mass above one, while bidder one has all its mass there. -/
theorem differentUniforms_not_identical : ¬ differentUniforms.HasIdenticalTypes := by
  intro h
  have hfirst : differentUniforms.θ 0 ⁻¹' Ioi (1 : ℝ) = ∅ := by
    ext ω
    simp [differentUniforms, auction, not_lt_of_ge ω.property.2]
  have hsecond : differentUniforms.θ 1 ⁻¹' Ioi (1 : ℝ) = univ := by
    ext ω
    simp [differentUniforms, auction, shiftedValue, ω.property.1]
  have heq := (h.θ_identical 0 1).measure_mem_eq (measurableSet_Ioi (a := (1 : ℝ)))
  simp [hfirst, hsecond] at heq

end MathEconLibTest.AtomlessTypes
