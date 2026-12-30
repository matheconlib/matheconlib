/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.ComparativeStatics.OpenPit
import Mathlib.Tactic.Linarith

/-!
# The first profitable expansion of an open pit

Add a single excavation budget to the static closure model of `OpenPit`. A union of
feasible pits can exceed the budget, so the unconstrained nesting proof no longer applies.
Instead, minimize load over all strictly better closed pits. This gives the exact threshold
for a gross profit gain, allowing changes of pit and arbitrary ties. Expansion costs are
excluded. The objective may be realized profit or expected profit before a survey.
-/

@[expose] public section

open MathEconLib.Choice

namespace MathEconLibExamples.ComparativeStatics.OpenPit

variable {B R : Type*} [CommRing R] [LinearOrder R]

/-- Total excavation, including overburden. -/
def load (mass : B → R) (s : Finset B) : R := ∑ i ∈ s, mass i

/-- Prerequisite-closed pits within the excavation budget. -/
def capped (needs : B → B → Prop) (mass : B → R) (k : R) : Set (Finset B) :=
  {s | s ∈ feasible needs ∧ load mass s ≤ k}

/-- Optimal pits at budget `k` for an objective `v`, such as `(profit output cost · p)`. -/
def best (needs : B → B → Prop) (mass : B → R) (k : R) (v : Finset B → R) :
    Set (Finset B) := ChoiceFunction.ofValue v (capped needs mass k)

variable {needs : B → B → Prop} {mass : B → R} {k : R} {v : Finset B → R}
  {s : Finset B}

/-- The empty pit makes every nonnegative budget attainable. -/
theorem best_nonempty [Finite B] (hk : 0 ≤ k) : (best needs mass k v).Nonempty := by
  classical
  let := Fintype.ofFinite B
  let menu := Finset.univ.filter fun a ↦ a ∈ capped needs mass k
  have hm (a : Finset B) : a ∈ menu ↔ a ∈ capped needs mass k := by simp [menu]
  have he : ∅ ∈ menu := (hm ∅).mpr ⟨by simp [feasible], by simpa [load] using hk⟩
  obtain ⟨a, ha, h⟩ := menu.exists_max_image v ⟨∅, he⟩
  exact ⟨a, (ChoiceFunction.mem_ofValue _).mpr ⟨(hm a).mp ha, fun b hb ↦ h b ((hm b).mpr hb)⟩⟩

/-- Either the incumbent is globally optimal or an attained minimum expansion
threshold works simultaneously for every new budget and every optimizer. -/
theorem first_expansion [Finite B] (hs : s ∈ best needs mass k v) :
    s ∈ ChoiceFunction.ofValue v (feasible needs) ∨
      ∃ a ∈ feasible needs, v s < v a ∧ k < load mass a ∧
        ∀ K, ∀ b ∈ best needs mass K v, v s < v b ↔ load mass a ≤ K := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨⟨hclosed, _⟩, hmax⟩ := (ChoiceFunction.mem_ofValue _).mp hs
  let better := Finset.univ.filter fun a ↦ a ∈ feasible needs ∧ v s < v a
  have hm (a : Finset B) : a ∈ better ↔ a ∈ feasible needs ∧ v s < v a := by simp [better]
  by_cases he : better.Nonempty
  · right
    obtain ⟨a, ha, hmin⟩ := better.exists_min_image (load mass) he
    obtain ⟨hac, hav⟩ := (hm a).mp ha
    refine ⟨a, hac, hav, lt_of_not_ge (fun h ↦ hav.not_ge (hmax (a := a) ⟨hac, h⟩)), ?_⟩
    intro K b hb
    obtain ⟨⟨hbc, hbk⟩, hbmax⟩ := (ChoiceFunction.mem_ofValue _).mp hb
    exact ⟨fun h ↦ (hmin b ((hm b).mpr ⟨hbc, h⟩)).trans hbk,
      fun h ↦ hav.trans_le (hbmax (a := a) ⟨hac, h⟩)⟩
  · left
    exact (ChoiceFunction.mem_ofValue _).mpr ⟨hclosed, fun a ha ↦
      le_of_not_gt fun h ↦ he ⟨a, (hm a).mpr ⟨ha, h⟩⟩⟩

/-- A nonnegative excavation charge supporting the incumbent and complementary to slack
bounds the gain at every alternative capacity. Such a charge need not exist for lumpy pits. -/
theorem expansion_bound [IsStrictOrderedRing R] {r K : R} {t : Finset B}
    (hr : 0 ≤ r) (hslack : r * (k - load mass s) = 0)
    (hs : s ∈ ChoiceFunction.ofValue (fun a ↦ v a - r * load mass a) (feasible needs))
    (ht : t ∈ capped needs mass K) : v t - v s ≤ r * (K - k) := by
  have h : v t - r * load mass t ≤ v s - r * load mass s :=
    ((ChoiceFunction.mem_ofValue _).mp hs).2 ht.1
  linarith only [h, hslack, mul_le_mul_of_nonneg_left ht.2 hr]

end MathEconLibExamples.ComparativeStatics.OpenPit
