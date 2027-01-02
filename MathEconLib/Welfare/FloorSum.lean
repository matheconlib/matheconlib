/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Welfare.Representation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Worst-off welfare with aggregate tie-breaking

Utilities are measured on a given common cardinal scale. Maximizing the least utility rules out
strict improvements for every agent, but can retain alternatives that are Pareto dominated.
Maximizing the aggregate utility among the least-utility maximizers removes that defect. This
is a two-stage welfare criterion, not full leximin or a normalization-invariant ordinal rule.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences
open scoped BigOperators

variable {I X : Type*} [Fintype I] [Nonempty I]

/-- The welfare of the worst-off agent. -/
noncomputable def floorScore (u : I → X → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i x)

/-- Aggregate cardinal welfare. -/
noncomputable def totalScore (u : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, u i x

/-- The set of outcomes that maximize the minimum individual welfare. -/
noncomputable def floorMaximizers (u : I → X → ℝ) (F : Set X) : Set X :=
  Choice.maximizers (Preference.ofUtility (floorScore u)) F

/-- Maximize aggregate welfare only within the worst-off welfare maximizers. -/
noncomputable def floorSumMaximizers (u : I → X → ℝ) (F : Set X) : Set X :=
  Choice.maximizers (Preference.ofUtility (totalScore u)) (floorMaximizers u F)

/-- Weak componentwise improvement cannot lower the welfare floor. -/
theorem floorScore_mono (u : I → X → ℝ) {x y : X} (h : ∀ i, u i x ≤ u i y) :
    floorScore u x ≤ floorScore u y := by
  unfold floorScore
  apply Finset.le_inf'
  intro i hi
  exact (Finset.inf'_le _ hi).trans (h i)

/-- If every agent strictly improves, so does the welfare floor. -/
theorem floorScore_strict (u : I → X → ℝ) {x y : X} (h : ∀ i, u i x < u i y) :
    floorScore u x < floorScore u y := by
  unfold floorScore
  apply (Finset.lt_inf'_iff _).2
  intro i hi
  exact (Finset.inf'_le _ hi).trans_lt (h i)

/-- A finite nonempty feasible set attains the two-stage welfare criterion. -/
theorem floorSum_nonempty (u : I → X → ℝ) {F : Set X}
    (hF : F.Finite) (hne : F.Nonempty) : (floorSumMaximizers u F).Nonempty := by
  have hm : (floorMaximizers u F).Nonempty :=
    Choice.maximizers_nonempty_of_finite (CompletePreference.ofUtility (floorScore u)) hF hne
  have hf : (floorMaximizers u F).Finite :=
    hF.subset (Choice.maximizers_subset (Preference.ofUtility (floorScore u)) F)
  exact Choice.maximizers_nonempty_of_finite (CompletePreference.ofUtility (totalScore u)) hf hm

/-- Worst-off welfare alone ensures only weak Pareto efficiency. -/
theorem floor_weakPareto {R : I → Preference X} {u : I → X → ℝ}
    (hu : ∀ i, (R i).IsRepresentedBy (u i)) {F : Set X} {x : X}
    (hx : x ∈ floorMaximizers u F) : IsWeaklyParetoEfficient R F x := by
  obtain ⟨hxf, hxmax⟩ := (Choice.mem_maximizers (Preference.ofUtility (floorScore u))).mp hx
  refine ⟨hxf, fun y hy himp ↦ ?_⟩
  have h := floorScore_strict u (fun i ↦ (hu i).lt_iff_lt.mp (himp i))
  exact (not_lt_of_ge (show floorScore u y ≤ floorScore u x from hxmax y hy)) h

/-- Aggregate welfare tie-breaking makes every selected outcome Pareto efficient. No
finiteness of the feasible set is required once a two-stage maximizer exists. -/
theorem floorSum_pareto {R : I → Preference X} {u : I → X → ℝ}
    (hu : ∀ i, (R i).IsRepresentedBy (u i)) {F : Set X} {x : X}
    (hx : x ∈ floorSumMaximizers u F) : IsParetoEfficient R F x := by
  obtain ⟨hxfloor, hxmax⟩ :=
    (Choice.mem_maximizers (Preference.ofUtility (totalScore u))).mp hx
  obtain ⟨hxf, hfloorMax⟩ :=
    (Choice.mem_maximizers (Preference.ofUtility (floorScore u))).mp hxfloor
  refine (isParetoEfficient_iff R F x).mpr ⟨hxf, fun y hy himp ↦ ?_⟩
  have hweak (i) := (hu i x y).mp ((unanimousPreference_le_iff R x y).mp himp.1 i)
  obtain ⟨j, hj⟩ := himp.2
  have hstrict : u j x < u j y := (hu j).lt_iff_lt.mp hj
  have hfloor := floorScore_mono u hweak
  have hyfloor : y ∈ floorMaximizers u F :=
    (Choice.mem_maximizers (Preference.ofUtility (floorScore u))).mpr
      ⟨hy, fun z hz ↦ show floorScore u z ≤ floorScore u y from
        (show floorScore u z ≤ floorScore u x from hfloorMax z hz).trans hfloor⟩
  have hs : totalScore u x < totalScore u y :=
    Finset.sum_lt_sum (fun i _ ↦ hweak i) ⟨j, Finset.mem_univ _, hstrict⟩
  exact (not_lt_of_ge (show totalScore u y ≤ totalScore u x from hxmax y hyfloor)) hs

end MathEconLib.Welfare
