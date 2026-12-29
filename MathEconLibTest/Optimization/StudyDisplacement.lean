/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.StudyDisplacement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A project displaced by the study fee

One indivisible project costs 8. Gross benefits are 18 or 0 with equal
probability. The best fixed choice earns 1. The informed plan earns 5
before paying the fee, provided the project still fits.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.StudyDisplacement

open MathEconLib.Probability MathEconLib.Optimization.SharedStudy
open MathEconLib.Optimization.StudyDisplacement MathEconLib.Optimization.ServiceCover

/-- Build the one project or do nothing. -/
def menu : Finset (Finset Unit) := {{()}, ∅}

/-- Gross conditional project benefit. -/
def gain (t : Bool) (_ : Unit) : ℝ := if t then 18 else 0

theorem available : menu.Nonempty := by unfold menu; simp

private theorem value (z : Unit → ℝ) :
    best (fun _ ↦ 8) available z = max (z () - 8) 0 := by
  unfold best menu
  rw [Finset.sup'_insert (by simp), Finset.sup'_singleton]
  simp only [Finset.sum_singleton, Finset.sum_empty]

private theorem blind :
    best (fun _ ↦ 8) available (prior FinDist.uniform gain) = 1 := by
  norm_num [value, prior, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain]

private theorem separate : fee FinDist.uniform gain (fun _ ↦ 8) available = 4 := by
  unfold fee
  rw [blind]
  norm_num [value, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain]

/-- The study price increases one for one with budget slack up to 4. -/
theorem price (B : ℝ) (hB : 8 ≤ B) :
    threshold FinDist.uniform gain (fun _ ↦ 8) available B = min (B - 8) 4 := by
  let p := threshold FinDist.uniform gain (fun _ ↦ 8) available B
  apply le_antisymm
  · refine le_min ?_ ((threshold_le_fee _ _ _ _ _).trans_eq separate)
    change p ≤ B - 8
    by_contra! h
    obtain ⟨b, hb, hp⟩ := (attained FinDist.uniform gain (fun _ ↦ 8) available B).1
    have he (t : Bool) : b t = ∅ := by
      obtain ⟨hm, hc⟩ := hb t
      simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ht | ht
      · change cost (fun _ ↦ (8 : ℝ)) (b t) + p ≤ B at hc
        rw [ht, cost, Finset.sum_singleton] at hc
        linarith
      · exact ht
    simp only [he, Finset.sum_empty, FinDist.expect_const, blind] at hp
    change 1 ≤ 0 - p at hp
    linarith
  · apply (pays_iff _ _ _ _ _ _).mp
    obtain ⟨b, hb, hp⟩ := (study_pays_iff FinDist.uniform gain (fun _ ↦ 8) available
      (min (B - 8) 4)).mpr ((min_le_right _ _).trans_eq separate.symm)
    refine ⟨b, fun t ↦ ⟨hb t, ?_⟩, hp⟩
    have hm := hb t
    simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ht | ht <;> simp only [ht, cost, Finset.sum_singleton, Finset.sum_empty] <;>
      linarith [min_le_left (B - 8) (4 : ℝ)]

example (p : ℝ) : Pays FinDist.uniform gain (fun _ ↦ 8) available 10 p ↔ p ≤ 2 := by
  rw [pays_iff, price 10 (by norm_num)]
  norm_num

end MathEconLibTest.StudyDisplacement
