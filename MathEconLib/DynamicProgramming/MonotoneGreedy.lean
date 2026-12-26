/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Monotone greedy choices with ties

For a given continuation table, increasing differences and rising menus make
the least and greatest greedy actions monotone. The table may in particular
be the discounted fixed point. Other selections can decrease even on constant
menus with equal payoffs. This applies the Milgrom–Shannon and Topkis results
from `MathEconLib.ComparativeStatics`.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteDecisionProblem

open Choice ComparativeStatics NNReal

variable {S A : Type*} [Preorder S] [LinearOrder A] (D : FiniteDecisionProblem S A)

/-- Extremal ways of breaking ties give monotone greedy policies. The hypotheses
concern the one-step objective at the supplied continuation table. -/
theorem exists_monotone_greedy_extrema (β : ℝ≥0) (v : S → ℝ)
    (menus : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (↑(D.feasible s) : Set A) ↑(D.feasible t))
    (inc : ∀ ⦃a b s t⦄, a ≤ b → s ≤ t →
      D.objective β v s b + D.objective β v t a ≤
        D.objective β v t b + D.objective β v s a) :
    ∃ lo hi : S → A, Monotone lo ∧ Monotone hi ∧ ∀ s,
      IsLeast (ChoiceFunction.ofValue (D.objective β v s) ↑(D.feasible s)) (lo s) ∧
      IsGreatest (ChoiceFunction.ofValue (D.objective β v s) ↑(D.feasible s)) (hi s) := by
  let G := fun s ↦ ChoiceFunction.ofValue (D.objective β v s) ↑(D.feasible s)
  have rise {s t : S} (hst : s ≤ t) : StrongSetLE (G s) (G t) :=
    strongSetLE_ofValue (f := fun a s ↦ D.objective β v s a)
      (fun _ ↦ quasisupermodular_of_linearOrder _)
      (singleCrossing_ofUtility_of_increasingDifferences inc) hst (menus hst)
  have endpoints (s : S) : ∃ a b, IsLeast (G s) a ∧ IsGreatest (G s) b := by
    have hf : (G s).Finite := (D.feasible s).finite_toSet.subset
      (fun _ h ↦ ((ChoiceFunction.mem_ofValue _).mp h).1)
    obtain ⟨x, hx, hmax⟩ := D.exists_maximizer β v s
    have hx' : x ∈ G s := (ChoiceFunction.mem_ofValue _).mpr ⟨hx, fun y hy ↦ hmax y hy⟩
    have hn : hf.toFinset.Nonempty := ⟨x, hf.mem_toFinset.mpr hx'⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ id hn
    obtain ⟨b, hb, hmax'⟩ := Finset.exists_max_image _ id hn
    exact ⟨a, b, ⟨hf.mem_toFinset.mp ha, fun y hy ↦ hmin y (hf.mem_toFinset.mpr hy)⟩,
      ⟨hf.mem_toFinset.mp hb, fun y hy ↦ hmax' y (hf.mem_toFinset.mpr hy)⟩⟩
  choose lo hi h using endpoints
  exact ⟨lo, hi, fun s t hst ↦ (rise hst).isLeast_le (h s).1 (h t).1,
    fun s t hst ↦ (rise hst).isGreatest_le (h s).2 (h t).2, h⟩

end MathEconLib.DynamicProgramming.FiniteDecisionProblem
