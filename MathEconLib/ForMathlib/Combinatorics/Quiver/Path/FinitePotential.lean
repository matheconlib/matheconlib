/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.List
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Duplicate-free lists for cycles and path minima

In a complete quiver, checking closed paths with duplicate-free intermediate lists suffices
to rule out negative cycles. With finitely many vertices and zero loop weights, the path
potential is attained by a path with a duplicate-free intermediate list.
-/

@[expose] public section

namespace Quiver.Complete

variable {α : Type*} {w : α → α → ℝ}

private theorem addWeight_path_append (a x b : α) (l m : List α) :
    (path a (l ++ x :: m) b).addWeight (weight w) =
      (path a l x).addWeight (weight w) + (path x m b).addWeight (weight w) := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih => simp only [List.cons_append, addWeight_path_cons, ih, add_assoc]

private theorem addWeight_eq_zero_or_path {a b : Complete α} (p : Path a b) :
    (a = b ∧ p.addWeight (weight w) = 0) ∨
      ∃ l, p.addWeight (weight w) = (path a.as l b.as).addWeight (weight w) := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    rw [Path.addWeight_cons, weight_apply]
    rcases ih with ⟨rfl, h⟩ | ⟨l, h⟩
    · exact Or.inr ⟨[], by simp [h]⟩
    · exact Or.inr ⟨l ++ [b.as], by simp [h, addWeight_path_append]⟩

/-- Delete repeated intermediate vertices without increasing weight, assuming nonnegativity
only for the closed paths with duplicate-free intermediate lists. -/
private theorem exists_nodup_addWeight_le
    (h : ∀ a l, l.Nodup → 0 ≤ (path a l a).addWeight (weight w))
    (a b : α) (l : List α) :
    ∃ m : List α, m.Nodup ∧
      (path a m b).addWeight (weight w) ≤ (path a l b).addWeight (weight w) := by
  classical
  induction l generalizing a with
  | nil => exact ⟨[], List.nodup_nil, le_rfl⟩
  | cons x l ih =>
    obtain ⟨m, hm, hle⟩ := ih x
    by_cases hx : x ∈ m
    · obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hx
      rw [addWeight_path_append] at hle
      have hcycle := h x pre hm.of_append_left
      refine ⟨x :: post, hm.of_append_right, ?_⟩
      simpa only [addWeight_path_cons] using
        add_le_add_right ((le_add_of_nonneg_left hcycle).trans hle) (w a x)
    · exact ⟨x :: m, List.nodup_cons.mpr ⟨hx, hm⟩,
        by simpa only [addWeight_path_cons] using add_le_add_right hle (w a x)⟩

/-- To rule out negative cycles, it suffices to check the nonempty closed paths whose
intermediate lists have no duplicates. The empty intermediate list tests the single loop. -/
theorem hasNoNegativeCycle_iff_nodup :
    HasNoNegativeCycle (weight w) ↔
      ∀ a l, l.Nodup → 0 ≤ (path a l a).addWeight (weight w) := by
  refine ⟨fun h a l _ ↦ h (path a l a), fun h a p ↦ ?_⟩
  rcases addWeight_eq_zero_or_path p with ⟨_, hp⟩ | ⟨l, hp⟩
  · rw [hp]
  · obtain ⟨m, hm, hle⟩ := exists_nodup_addWeight_le h a.as a.as l
    exact (h a.as m hm).trans (hle.trans_eq hp.symm)

/-- On a finite type with zero loop weights and no negative cycle, the path potential is a
minimum attained by a path with duplicate-free intermediate vertices. The zero loop at an
anchor represents the weight of the empty path to itself. -/
theorem exists_nodup_pathPotential_eq [Finite α] (h : HasNoNegativeCycle (weight w))
    (hloop : ∀ a, w a a = 0) (a b : α) :
    ∃ l : List α, l.Nodup ∧
      pathPotential (weight w) (mk a) (mk b) = (path a l b).addWeight (weight w) := by
  classical
  let := (nonempty_fintype α).some
  obtain ⟨l, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset {l : List α // l.Nodup})
    (fun l ↦ (path a l.val b).addWeight (weight w))
    ⟨⟨[], List.nodup_nil⟩, Finset.mem_univ _⟩
  refine ⟨l.val, l.prop, le_antisymm (h.pathPotential_le (path b [] a) (path a l.val b)) ?_⟩
  apply le_ciInf
  intro p
  rcases addWeight_eq_zero_or_path p with ⟨hab, hp⟩ | ⟨m, hp⟩
  · have heq : a = b := Complete.mk.inj hab
    subst b
    rw [hp]
    simpa [hloop] using hmin ⟨[], List.nodup_nil⟩ (Finset.mem_univ _)
  · obtain ⟨s, hs, hle⟩ := exists_nodup_addWeight_le
      (hasNoNegativeCycle_iff_nodup.mp h) a b m
    exact (hmin ⟨s, hs⟩ (Finset.mem_univ _)).trans (hle.trans_eq hp.symm)

end Quiver.Complete

end
