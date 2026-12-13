/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Matching.Contracts.BlockingVertexCover
import Mathlib.Tactic.FinCases

/-!
# Blocking vertex cover: triangle example

Three observed pairs forming a triangle force two blocking contracts,
although each pair alone forces only one.
-/

namespace MathEconLibTest.Matching.BlockingVertexCover

open MathEconLib.Matching.BlockingVertexCover

/-- The triangle of observed pairs on three contracts. -/
def triangle : Set (Set (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}

theorem triangle_isObservedPairs : IsObservedPairs triangle := by
  intro e he
  simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨0, 2, by decide, rfl⟩

/-- No single contract covers the triangle. -/
theorem triangle_no_single_cover (v : Fin 3) :
    ¬ IsVertexCover triangle {v} := by
  intro h
  fin_cases v
  · obtain ⟨w, hw, hwK⟩ := h {1, 2} (by simp [triangle])
    simp at hw hwK
    rcases hw with rfl | rfl <;> simp at hwK
  · obtain ⟨w, hw, hwK⟩ := h {0, 2} (by simp [triangle])
    simp at hw hwK
    rcases hw with rfl | rfl <;> simp at hwK
  · obtain ⟨w, hw, hwK⟩ := h {0, 1} (by simp [triangle])
    simp at hw hwK
    rcases hw with rfl | rfl <;> simp at hwK

/-- Two contracts do cover the triangle, and are realized as exactly the
blocking set of a consistent choice function. -/
theorem triangle_two_blockers :
    ∃ C : MathEconLib.Choice.ChoiceFunction (Option (Fin 3)),
      Consistent triangle C ∧ (blockingSet C).ncard = 2 := by
  have hK : IsVertexCover triangle {0, 1} := by
    intro e he
    simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  obtain ⟨C, hC, hCK⟩ :=
    exists_consistent_blockingSet_eq triangle_isObservedPairs hK
  exact ⟨C, hC, by rw [hCK]; exact Set.ncard_pair (by decide)⟩

/-- Every consistent choice function for the triangle has at least two
blocking contracts. -/
theorem triangle_at_least_two_blockers
    {C : MathEconLib.Choice.ChoiceFunction (Option (Fin 3))}
    (hC : Consistent triangle C) :
    2 ≤ (blockingSet C).ncard := by
  have hcover := isVertexCover_blockingSet triangle_isObservedPairs hC
  by_contra hlt
  push Not at hlt
  have hsub : (blockingSet C).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨a, ha, haK⟩ := hcover {0, 1} (by simp [triangle])
  obtain ⟨b, hb, hbK⟩ := hcover {1, 2} (by simp [triangle])
  obtain ⟨c, hc, hcK⟩ := hcover {0, 2} (by simp [triangle])
  have hab : a = b := hsub haK hbK
  have hac : a = c := hsub haK hcK
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  omega

end MathEconLibTest.Matching.BlockingVertexCover
