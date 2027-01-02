/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ResilientCover

/-!
# Two disaster footprints

Each disaster leaves two of three sites usable. One further failure is allowed.
Buying the local pair costs two in each scenario. The common plan costs three.
-/

namespace MathEconLibTest.ResilientCover

open MathEconLib.Optimization.ResilientCover MathEconLib.Optimization.ServiceCover

/-- The middle site remains available in both initial disasters. -/
public def footprint (storm : Bool) : Finset (Fin 3) :=
  if storm then {0, 1} else {1, 2}

/-- Each site costs one budget unit. -/
public def price (_ : Fin 3) : ℤ := 1

example (storm : Bool) :
    survives (fun _ : Unit ↦ footprint storm) (fun _ ↦ 1) (fun _ ↦ 1) (footprint storm) ∧
      cost price (footprint storm) = 2 := by
  rw [survives_iff]
  cases storm <;> decide

example (b : ℤ) :
    (∃ t, survives footprint (fun _ ↦ 1) (fun _ ↦ 1) t ∧ cost price t ≤ b) ↔ 3 ≤ b := by
  have hs : survives footprint (fun _ ↦ 1) (fun _ ↦ 1) Finset.univ := by
    rw [survives_iff]
    decide
  have he : cost price Finset.univ =
      bound (incidence footprint) price (fun _ ↦ ↑(required 1 1)) (fun _ ↦ 1) := by decide
  rw [MathEconLib.Optimization.ResilientCover.affordable_iff_of_tight
    footprint _ _ _ price (fun _ ↦ 1) (by intro; decide) hs he, ← he]
  rw [show cost price Finset.univ = 3 by decide]

-- A closure with no remaining demand needs no reserve.
example : survives (fun _ : Unit ↦ (∅ : Finset (Fin 3))) (fun _ ↦ 0) (fun _ ↦ 5) ∅ := by
  rw [survives_iff]
  decide

-- The two tight catchments also certify the answer for arbitrary nonnegative costs.
example (c : Fin 3 → ℤ) (hc : ∀ j, 0 ≤ c j) (b : ℤ) :
    (∃ t, survives footprint (fun _ ↦ 1) (fun _ ↦ 1) t ∧ cost c t ≤ b) ↔
      cost c Finset.univ ≤ b := by
  apply affordable_iff_of_mandatory _ _ _ _ _ hc
  · rw [survives_iff]
    decide
  · decide

-- A second additional failure defeats even the full network.
example : ¬ ∃ t, survives footprint (fun _ ↦ 1) (fun _ ↦ 2) t := by
  rintro ⟨t, ht⟩
  have h := ((survives_iff _ _ _ _).mp ht false).trans
    (Finset.card_le_card Finset.inter_subset_right)
  exact (by decide : ¬ required 1 2 ≤ (footprint false).card) h

end MathEconLibTest.ResilientCover
