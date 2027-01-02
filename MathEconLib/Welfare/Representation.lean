/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Preferences.Representation.Basic
public import MathEconLib.Welfare.Pareto
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Utility representations of Pareto comparisons

Use `isParetoEfficient_iff_maximalFor` to compare feasible outcomes by their utility profiles.
For weak efficiency, the relevant improvement is strict in every coordinate. Each agent may use a
different preordered utility scale.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences

variable {I X : Type*} {V : I → Type*} [∀ i, Preorder (V i)]
    {R : I → Preference X} {u : (i : I) → X → V i} {F : Set X} {x y : X}

/-- The utility profile represents unanimous weak preference in the pointwise order. -/
theorem isRepresentedBy_unanimousPreference (hu : ∀ i, (R i).IsRepresentedBy (u i)) :
    (unanimousPreference R).IsRepresentedBy (fun z i ↦ u i z) :=
  fun a b ↦ forall_congr' fun i ↦ hu i a b

/-- A Pareto improvement strictly increases the utility profile in the product order. -/
theorem paretoImprovement_iff_lt (hu : ∀ i, (R i).IsRepresentedBy (u i)) :
    ParetoImprovement R x y ↔ (fun i ↦ u i x) < (fun i ↦ u i y) :=
  (unanimousPreference_lt_iff R x y).symm.trans (isRepresentedBy_unanimousPreference hu).lt_iff_lt

/-- A unanimous strict improvement strictly increases each agent's utility. -/
theorem unanimousStrictImprovement_iff_strongLT (hu : ∀ i, (R i).IsRepresentedBy (u i)) :
    UnanimousStrictImprovement R x y ↔ StrongLT (fun i ↦ u i x) (fun i ↦ u i y) :=
  forall_congr' fun i ↦ (hu i).lt_iff_lt

/-- A feasible outcome is Pareto efficient exactly when its utility profile is maximal. -/
theorem isParetoEfficient_iff_maximalFor (hu : ∀ i, (R i).IsRepresentedBy (u i)) :
    IsParetoEfficient R F x ↔ MaximalFor (· ∈ F) (fun z i ↦ u i z) x := by
  rw [isParetoEfficient_iff_maximal, (Preference.isRepresentedBy_iff_toPreorder_eq_lift ..).mp
    (isRepresentedBy_unanimousPreference hu)]
  rfl

/-- Weak efficiency rules out feasible outcomes with a strict gain in every utility. -/
theorem isWeaklyParetoEfficient_iff_forall_not_strongLT (hu : ∀ i, (R i).IsRepresentedBy (u i)) :
    IsWeaklyParetoEfficient R F x ↔
      x ∈ F ∧ ∀ y ∈ F, ¬ StrongLT (fun i ↦ u i x) (fun i ↦ u i y) :=
  and_congr_right' (forall₂_congr fun _ _ ↦ (unanimousStrictImprovement_iff_strongLT hu).not)

/-- The aggregate rank gain bounds the number of strictly improving agent-step pairs.
An agent who benefits in several steps counts once at each such step. If at least
k agents benefit strictly at every step, the chain spends at least k units per step.

Adapted from [Sven Benson's proof](https://github.com/matheconlib/matheconlib/pull/1927#pullrequestreview-6540348292). -/
theorem strictGainCount_le_of_paretoImprovement_chain [Fintype I]
    (rank : I → X → ℕ) (hr : ∀ i, (R i).IsRepresentedBy (rank i))
    (path : ℕ → X) (n : ℕ)
    (step : ∀ k < n, ParetoImprovement R (path k) (path (k + 1))) :
    (∑ i, rank i (path 0)) +
      (∑ k ∈ Finset.range n, ∑ i, if rank i (path k) < rank i (path (k + 1)) then 1 else 0) ≤
        ∑ i, rank i (path n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    refine (Nat.add_le_add_right (ih fun k hk => step k (Nat.lt_succ_of_lt hk)) _).trans ?_
    rw [← Finset.sum_add_distrib]
    have hp := (paretoImprovement_iff_lt (u := rank) hr).mp (step n (Nat.lt_succ_self n))
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : rank i (path n) ≤ rank i (path (n + 1)) := hp.le i
    split <;> omega

/-- Each Pareto improvement spends at least one unit of the remaining rank budget.
The ranks only need to represent the preferences and may use different scales.
The bound charges neither the number of feasible outcomes nor the number of ties.
For N agents reassigned among N fixed bundles, with individual ranks in {0, …, N−1},
the chain has length at most N(N−1). If at least two agents strictly improve at every
step, the stronger theorem gives N(N−1)/2. -/
theorem length_le_of_paretoImprovement_chain [Fintype I]
    (rank : I → X → ℕ) (hr : ∀ i, (R i).IsRepresentedBy (rank i))
    (path : ℕ → X) (n : ℕ)
    (step : ∀ k < n, ParetoImprovement R (path k) (path (k + 1))) :
    (∑ i, rank i (path 0)) + n ≤ ∑ i, rank i (path n) := by
  refine le_trans (Nat.add_le_add_left ?_ _)
    (strictGainCount_le_of_paretoImprovement_chain rank hr path n step)
  calc
    n = ∑ _k ∈ Finset.range n, 1 := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨_, i, hi⟩ := Pi.lt_def.mp
        ((paretoImprovement_iff_lt (u := rank) hr).mp (step k (Finset.mem_range.mp hk)))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact le_of_eq (ite_eq_left hi).symm

end MathEconLib.Welfare
