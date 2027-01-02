/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.BinaryAuditExposure
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Binary audit exposure regression cases -/

@[expose] public section
namespace MathEconLibTest.Econometrics.BinaryAuditExposure

open MathEconLib.Identification
open MathEconLib.Examples.Econometrics.BinaryAuditExposure

/-- A single disputed block with a payment of two gives attainable endpoints
zero and two, but no payment of one. A convex interval would be wrong. -/
theorem hole_in_identified_set :
    (0 : ℝ) ∈ exposureSet (fun _ : Unit => 2) 1 (fun _ => false) ∧
      (2 : ℝ) ∈ exposureSet (fun _ : Unit => 2) 1 (fun _ => false) ∧
      (1 : ℝ) ∉ exposureSet (fun _ : Unit => 2) 1 (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (mem_exposureSet_iff _ _ _ _).mpr
    exact ⟨∅, by simp, by simp [exposure]⟩
  · apply (mem_exposureSet_iff _ _ _ _).mpr
    exact ⟨{()}, by simp, by norm_num [exposure, flipGain]⟩
  · intro h
    unfold exposureSet at h
    obtain ⟨⟨f, z⟩, _, _, he⟩ := mem_identifiedSet.mp h
    change exposure (fun _ : Unit => 2) f = 1 at he
    cases e : f () <;> norm_num [exposure, e] at he

/-- Two zero-reported blocks have total possible bill five, but the shared
one-error budget only allows at most three. The larger single change attains it. -/
theorem shared_budget_sharp :
    (3 : ℝ) ∈ exposureSet (![2, 3] : Fin 2 → ℝ) 1 (fun _ => false) ∧
      ∀ y ∈ exposureSet (![2, 3] : Fin 2 → ℝ) 1 (fun _ => false), y ≤ 3 := by
  constructor
  · apply (mem_exposureSet_iff _ _ _ _).mpr
    exact ⟨{1}, by simp, by norm_num [exposure, flipGain, Fin.sum_univ_two]⟩
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := (mem_exposureSet_iff _ _ _ _).mp hy
    by_cases he : s = ∅
    · subst s
      norm_num [exposure, Fin.sum_univ_two]
    · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      fin_cases i <;> norm_num [exposure, flipGain, Fin.sum_univ_two]

/-- Full payment recovery differs from full record recovery. A zero-priced
block can vary without changing the payment target. -/
theorem zero_increment_identified :
    IsPointIdentified (models (I := Unit) 1) Prod.snd
      (exposure (fun _ : Unit => 0) ∘ Prod.fst) (fun _ => false) :=
  (exposure_point_iff _ _ _).mpr (Or.inr (fun _ => rfl))

end MathEconLibTest.Econometrics.BinaryAuditExposure
