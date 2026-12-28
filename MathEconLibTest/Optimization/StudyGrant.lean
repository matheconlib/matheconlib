/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.StudyGrant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Participation versus restoration

A government with budget 8 can build a large project costing 8, a small
one costing 2, or neither. A favorable report gives net benefits 8 and 6.
An unfavorable report makes both projects unprofitable. The reports are
equally likely. A study costing 2 requires a grant of 1 for participation
and 2 for full restoration.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.StudyGrant

open MathEconLib.Probability MathEconLib.Optimization.SharedStudy
open MathEconLib.Optimization.StudyGrant MathEconLib.Optimization.StudyDisplacement
open MathEconLib.Optimization.ServiceCover

/-- The two sites compete for one appropriation. -/
def menu : Finset (Finset Bool) := {{true}, {false}, ∅}

/-- Gross returns conditional on the report. -/
def gain (t i : Bool) : ℝ := if t then (if i then 16 else 8) else 0

/-- Construction costs. -/
def bill (i : Bool) : ℝ := if i then 8 else 2

private theorem avail : menu.Nonempty := by unfold menu; simp

private theorem fits (s : Finset Bool) (hs : s ∈ menu) : cost bill s ≤ 8 := by
  simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> norm_num [cost, bill]

private theorem opt (z : Bool → ℝ) :
    best bill avail z = max (z true - 8) (max (z false - 2) 0) := by
  unfold best menu
  rw [Finset.sup'_insert (by simp), Finset.sup'_insert (by simp), Finset.sup'_singleton]
  simp only [Finset.sum_singleton, Finset.sum_empty, bill, Bool.false_eq_true, ite_false, ite_true]

private theorem blind : best bill avail (prior FinDist.uniform gain) = 2 := by
  norm_num [opt, prior, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain]

private theorem full :
    FinDist.uniform.expect (fun t ↦ best bill avail (gain t)) = 4 := by
  norm_num [opt, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain]

-- Any positive domestic payment leaves at most the small project.
private theorem reduced (p : ℝ) (hp : 0 < p) (b : Bool → Finset Bool)
    (hb : ∀ t, b t ∈ menu ∧ cost bill (b t) + p ≤ 8) :
    FinDist.uniform.expect (fun t ↦ ∑ i ∈ b t, (gain t i - bill i)) ≤ 3 := by
  have hm (t : Bool) : b t = {false} ∨ b t = ∅ := by
    obtain ⟨hs, hc⟩ := hb t
    simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with he | he
    · norm_num [he, cost, bill] at hc
      linarith
    · exact he
  rcases hm true with h₁ | h₁ <;> rcases hm false with h₂ | h₂ <;>
    norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, h₁, h₂, gain, bill]

private theorem ceiling : threshold FinDist.uniform gain bill avail 8 = 1 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hb, hp⟩ := (attained FinDist.uniform gain bill avail 8).1
    rw [blind] at hp
    linarith [reduced _ (by linarith : 0 < threshold FinDist.uniform gain bill avail 8) b hb]
  · apply (pays_iff _ _ _ _ _ _).mp
    refine ⟨fun t ↦ if t then {false} else ∅, ?_, ?_⟩
    · intro t
      cases t <;> norm_num [menu, cost, bill]
    · rw [blind]
      norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain, bill]

example : IsLeast {G | 0 ≤ G ∧ G ≤ 2 ∧ Pays FinDist.uniform gain bill avail 8 (2 - G)} 1 := by
  have h := adoption_minimum FinDist.uniform gain bill avail 8 2 fits (by norm_num)
  rw [ceiling] at h
  norm_num at h
  exact h

example : minimumGrant FinDist.uniform gain bill avail 8 2 = 2 := by
  have h := (minimum_attained FinDist.uniform gain bill avail 8 2 fits (by norm_num)).1
  obtain ⟨_, hc, b, hb, he, _⟩ := h
  apply le_antisymm hc
  by_contra! hl
  rw [full] at he
  linarith [reduced _ (sub_pos.mpr hl) b hb]

-- With a bill of 3 a grant can restore the optimum, but combined surplus is negative.
example : Restores FinDist.uniform gain bill avail 8 3 3 ∧
    fee FinDist.uniform gain bill avail - 3 = -1 := by
  constructor
  · exact (restores_iff _ _ _ _ _ _ _).mpr
      ⟨(minimum_attained FinDist.uniform gain bill avail 8 3 fits (by norm_num)).1.2.1, le_rfl⟩
  · rw [fee, full, blind]
    norm_num

end MathEconLibTest.StudyGrant
