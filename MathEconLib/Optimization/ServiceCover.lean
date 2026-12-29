/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Minimum-cost service coverage

A city opens a subset of candidate facilities. Each site contributes fixed service in
each district, simultaneously and additively. Binary contributions and a requirement
of two model backup coverage. Shared dispatch capacity would require a different model.

Pricing district requirements gives a lower bound after a correction for each site
whose priced service exceeds its cost. The correction uses the fact that each site
can open only once. A tight bound certifies the exact budget threshold, but discrete
plans need not admit tight prices.

This is the finite covering version of Lagrangian relaxation (Fisher, 1981,
"The Lagrangian Relaxation Method for Solving Integer Programming Problems", pp. 1–18).
-/

@[expose] public section

namespace MathEconLib.Optimization.ServiceCover

open Preferences

variable {I J : Type*} [Fintype I]
variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Total service delivered to district `i` by sites in `s`. -/
noncomputable def service (a : I → J → R) (s : Finset J) (i : I) : R :=
  ∑ j ∈ s, a i j

/-- Plans meeting every district requirement. -/
def feasible (a : I → J → R) (d : I → R) : Set (Finset J) :=
  {s | ∀ i, d i ≤ service a s i}

/-- Cost of opening the selected sites. -/
noncomputable def cost (c : J → R) (s : Finset J) : R := ∑ j ∈ s, c j

/-- Site cost net of the priced services it supplies. -/
noncomputable def reduced (a : I → J → R) (c : J → R) (p : I → R) (j : J) : R :=
  c j - ∑ i, p i * a i j

variable [Fintype J]

/-- Priced requirements corrected for all strictly negative reduced costs. -/
noncomputable def bound (a : I → J → R) (c : J → R) (d p : I → R) : R :=
  (∑ i, p i * d i) + ∑ j, min 0 (reduced a c p j)

variable (a : I → J → R) (c : J → R) (d p : I → R) (s : Finset J)

/-- The gap splits into priced surplus service and the cost of departing from
the cheapest unconstrained selection at these prices. -/
theorem cost_sub_bound :
    cost c s - bound a c d p =
      (∑ i, p i * (service a s i - d i)) +
      ((∑ j ∈ s, reduced a c p j) - ∑ j, min 0 (reduced a c p j)) := by
  have h : (∑ i, p i * service a s i) = ∑ j ∈ s, ∑ i, p i * a i j := by
    simp only [service, Finset.mul_sum]
    exact Finset.sum_comm
  unfold bound cost
  simp only [mul_sub, Finset.sum_sub_distrib, h, reduced]
  ring

/-- Local checks for tightness. Priced districts meet demand exactly, selected sites
have nonpositive reduced cost and omitted sites have nonnegative reduced cost.
Sites with zero reduced cost can appear on either side. -/
theorem tight_of_signs (hd : ∀ i, p i = 0 ∨ service a s i = d i)
    (hin : ∀ j ∈ s, reduced a c p j ≤ 0)
    (hout : ∀ j ∉ s, 0 ≤ reduced a c p j) :
    cost c s = bound a c d p := by
  rw [← sub_eq_zero, cost_sub_bound]
  have h₁ : (∑ i, p i * (service a s i - d i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hd i with h | h <;> simp [h]
  have h₂ : (∑ j ∈ s, reduced a c p j) = ∑ j, min 0 (reduced a c p j) := by
    calc
      _ = ∑ j ∈ s, min 0 (reduced a c p j) :=
        Finset.sum_congr rfl fun j hj ↦ (min_eq_right (hin j hj)).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ min_eq_left (hout j hj)
  rw [h₁, h₂, sub_self, add_zero]

variable [IsStrictOrderedRing R]


/-- Every feasible plan costs at least the corrected value of priced requirements. -/
theorem bound_le_cost (hp : ∀ i, 0 ≤ p i) (hs : s ∈ feasible a d) :
    bound a c d p ≤ cost c s := by
  rw [← sub_nonneg, cost_sub_bound]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hp i) (sub_nonneg.mpr (hs i))) (sub_nonneg.mpr ?_)
  calc
    _ ≤ ∑ j ∈ s, min 0 (reduced a c p j) :=
      Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ s) fun _ _ _ ↦ min_le_left _ _
    _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _

/-- A feasible plan attaining the price bound maximizes negative cost. -/
theorem mem_maximizers_of_tight (hp : ∀ i, 0 ≤ p i) (hs : s ∈ feasible a d)
    (he : cost c s = bound a c d p) :
    s ∈ Choice.maximizers (Preference.ofUtility fun t ↦ -cost c t) (feasible a d) := by
  rw [Choice.mem_maximizers_ofUtility]
  exact ⟨hs, fun t ht ↦ neg_le_neg (he.trans_le (bound_le_cost a c d p t hp ht))⟩

/-- With an attaining plan the price bound is the minimum sufficient budget. -/
theorem affordable_iff_of_tight (hp : ∀ i, 0 ≤ p i) (hs : s ∈ feasible a d)
    (he : cost c s = bound a c d p) (budget : R) :
    (∃ t ∈ feasible a d, cost c t ≤ budget) ↔ bound a c d p ≤ budget := by
  exact ⟨fun ⟨t, ht, hb⟩ ↦ (bound_le_cost a c d p t hp ht).trans hb,
    fun hb ↦ ⟨s, hs, he.trans_le hb⟩⟩

end MathEconLib.Optimization.ServiceCover
