/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.CapValues
public import MathEconLibExamples.Competition.JointCaps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Network expansion and the price of stored water

First compare the two capacity regimes from Michel Hua's two-link example. The first
link stays fixed and the second expands by one. Both link prices move.

Next consider a farmer who can pump zero, one or two units today. Each unit reduces
next period's available water by `ρ`. A downstream user values each remaining unit at
`v`, discounted by `β`. Relative to no pumping the damage is linear, with slope
`β * ρ * v`. This is a two-date comparison with enough initial stock for all choices,
fixed future marginal value and no uncertainty. For the economic interpretation take
`β, ρ ∈ [0,1]` and `v ≥ 0`. The identities do not require these restrictions.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Competition.CapValues

open MathEconLib.Competition.SupportingPrice
open MathEconLibExamples.Competition.JointCaps

/-- The endpoint prices value the additional unit at zero and one. The actual gain
is strictly between them. The unchanged first link becomes more expensive. -/
theorem link_expansion :
    let gain := twoLinkProblem.welfare (fun _ ↦ 1) - twoLinkProblem.welfare tightFlow
    0 ≤ gain ∧ gain ≤ 1 ∧ gain = 1 / 4 ∧ tightLinkPrice 0 < linkPrice 0 := by
  have h := Problem.welfare_change_bounds
    (Problem.mem_jointWelfareMaximizers_iff.mp twoLinkProblem_mem_jointWelfareMaximizers_tight).1
    (Problem.mem_jointWelfareMaximizers_iff.mp twoLinkProblem_mem_jointWelfareMaximizers).1
    twoLinkProblem_isPriceResponse_tight twoLinkProblem_isPriceResponse
    (fun k ↦ by fin_cases k <;> norm_num [tightLinkPrice])
    (fun k ↦ by fin_cases k <;> norm_num [linkPrice])
    (fun k ↦ by rw [linkLoad_twoLinkProblem_tightFlow, sub_self, mul_zero])
    (fun k ↦ by
      fin_cases k <;> norm_num [aggregate_twoLinkProblem, linkLoad, linkCapacity, linkPrice])
    (by simp [twoLinkProblem]) (by simp [twoLinkProblem])
  norm_num [linkPrice, tightLinkPrice, linkCapacity, tightLinkCapacity, Fin.sum_univ_two] at h
  exact ⟨sub_nonneg.mpr h.1, sub_le_iff_le_add.mpr h.2,
    by norm_num [Problem.welfare, Problem.totalBenefit, twoLinkProblem,
    tightFlow, Fin.sum_univ_two], by norm_num [linkPrice, tightLinkPrice]⟩

/-- One farmer with incremental benefits four and two, facing linear downstream damage. -/
def aquifer (β ρ v : ℝ) : Problem Unit (fun _ ↦ Fin 3) ℝ where
  feasible _ := Set.univ
  contribution _ q := ![0, 1, 2] q
  benefit _ q := ![0, 4, 6] q
  damage z := β * ρ * v * z

variable (β ρ v : ℝ)

/-- Observing exactly one unit identifies an interval of privately rationalizing
charges. Each endpoint allows a tie with another quantity. -/
theorem one_unit_iff (t : ℝ) :
    (aquifer β ρ v).IsPriceResponse (0 + t • LinearMap.id) (fun _ ↦ 1) ↔
      2 ≤ t ∧ t ≤ 4 := by
  rw [Problem.isPriceResponse_iff_price_bounds]
  constructor
  · rintro ⟨_, h⟩
    have lo := h () 2 (Set.mem_univ _)
    have hi := h () 0 (Set.mem_univ _)
    norm_num [aquifer] at lo hi
    exact ⟨lo, hi⟩
  · rintro ⟨hl, hu⟩
    refine ⟨fun _ ↦ Set.mem_univ _, fun i x _ ↦ ?_⟩
    fin_cases x <;> norm_num [aquifer, hl, hu]

/-- A farmer without a price always pumps two units. -/
theorem unpriced_response :
    (aquifer β ρ v).IsPriceResponse 0 (fun _ ↦ 2) := by
  refine Problem.isPriceResponse_iff.mpr fun _ ↦ ⟨Set.mem_univ _, fun x _ ↦ ?_⟩
  fin_cases x <;> norm_num [Set.mem_ofPred_eq, aquifer]

/-- Pricing each unit at the discounted downstream loss implements one unit when
that loss lies in the identified interval. -/
theorem one_unit_optimal (h : 2 ≤ β * ρ * v ∧ β * ρ * v ≤ 4) :
    (fun _ ↦ 1) ∈ (aquifer β ρ v).welfareMaximizers := by
  apply Problem.mem_welfareMaximizers_of_isPriceResponse (S := Set.univ)
    ((one_unit_iff β ρ v _).mpr h) (fun _ _ ↦ Set.mem_univ _)
  intro z _
  simp only [aquifer, zero_add,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.id_apply]
  linarith

/-- Exact cost of leaving extraction unpriced in all three regimes. Switching to
one unit saves discounted damage on one unit and gives up two of private benefit.
Switching to zero saves damage on two units and gives up six. -/
theorem unpriced_loss :
    IsGreatest ((fun a ↦ (aquifer β ρ v).welfare a -
      (aquifer β ρ v).welfare (fun _ ↦ 2)) '' (aquifer β ρ v).feasibleProfiles)
      (max 0 (max (β * ρ * v - 2) (2 * (β * ρ * v) - 6))) := by
  let gain := fun a ↦ (aquifer β ρ v).welfare a - (aquifer β ρ v).welfare (fun _ ↦ 2)
  have h₀ : gain (fun _ ↦ 0) = 2 * (β * ρ * v) - 6 := by
    norm_num [gain, aquifer, Problem.welfare, Problem.totalBenefit, Problem.aggregate]
    ring
  have h₁ : gain (fun _ ↦ 1) = β * ρ * v - 2 := by
    unfold gain
    rw [Problem.welfare_sub_eq _ ((β * ρ * v) • LinearMap.id)
      (fun _ : Empty ↦ LinearMap.id) Empty.elim]
    norm_num [aquifer, Problem.aggregate]
    ring
  have h₂ : gain (fun _ ↦ 2) = 0 := sub_self _
  rw [← h₀, ← h₁, ← h₂]
  constructor
  · have hm {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : max x y ∈ s := by
      rcases le_total x y with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    have mem (q : Fin 3) : gain (fun _ ↦ q) ∈ gain '' (aquifer β ρ v).feasibleProfiles :=
      ⟨_, fun _ ↦ Set.mem_univ _, rfl⟩
    exact hm (mem 2) (hm (mem 1) (mem 0))
  · rintro _ ⟨a, _, rfl⟩
    have he : a = fun _ ↦ a () := by funext i; cases i; rfl
    rw [he]
    generalize a () = q
    fin_cases q
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact le_max_left _ _

end MathEconLib.Examples.Competition.CapValues
