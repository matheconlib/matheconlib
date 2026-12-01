/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.JointCaps
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-link network

Two route operators send nonnegative flows `x` and `y` over a network of two links. Route `0`
uses both links and route `1` uses the first only, so the link loads are `x + y` and `x`, with
capacities `2` and `3 / 2`. Each operator has benefit `2q - q² / 2` for its flow `q`, and the
damage is zero. At the link prices `(1, 0)` each route pays `1` per unit of flow and both
operators choose the flow `1`. The loads are `(2, 1)`: the first cap binds and the second is
slack, with a zero price, so complementary slackness holds on both links, and the finite-family
theorem gives welfare maximization among the flows meeting both capacities.

A second check prices both links. At the link prices `(1 / 2, 1)` route `0` pays `3 / 2` and
route `1` pays `1 / 2` per unit of flow, so the operators choose the flows `(1 / 2, 3 / 2)`. With
capacities `2` and `1 / 2` both caps bind, and the theorem again gives welfare maximization.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.JointCaps

open Set MathEconLib.Competition.SupportingPrice

/-- Two routes; route `0` loads both links, route `1` the first link only. -/
def twoLinkProblem : Problem (Fin 2) (fun _ ↦ ℝ) (Fin 2 → ℝ) where
  feasible _ := Ici 0
  benefit _ q := 2 * q - q ^ 2 / 2
  contribution i q := ![q, if i = 0 then q else 0]
  damage _ := 0

/-- The load of link `k`. -/
def linkLoad (k : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k

/-- The capacities of the two links. -/
def linkCapacity : Fin 2 → ℝ := ![2, 3 / 2]

/-- The link prices: the first link is priced, the second is free. -/
def linkPrice : Fin 2 → ℝ := ![1, 0]

theorem aggregate_twoLinkProblem (a : Fin 2 → ℝ) :
    twoLinkProblem.aggregate a = ![a 0 + a 1, a 0] := by
  ext k
  fin_cases k <;> simp [Problem.aggregate, twoLinkProblem, Fin.sum_univ_two]

/-- Each route pays `1` per unit of flow at the link prices. -/
theorem linkPrice_contribution (i : Fin 2) (q : ℝ) :
    (0 + ∑ k, linkPrice k • linkLoad k) (twoLinkProblem.contribution i q) = q := by
  simp [linkPrice, linkLoad, twoLinkProblem, Fin.sum_univ_two]

/-- Both operators choose the flow `1` at the link prices. -/
theorem twoLinkProblem_isPriceResponse :
    twoLinkProblem.IsPriceResponse (0 + ∑ k, linkPrice k • linkLoad k) fun _ ↦ 1 := by
  refine Problem.isPriceResponse_iff.2 fun i ↦ ⟨show (0 : ℝ) ≤ 1 by norm_num, fun x _ ↦ ?_⟩
  change 2 * x - x ^ 2 / 2 - (0 + ∑ k, linkPrice k • linkLoad k) (twoLinkProblem.contribution i x) ≤
    2 * 1 - 1 ^ 2 / 2 - (0 + ∑ k, linkPrice k • linkLoad k) (twoLinkProblem.contribution i 1)
  rw [linkPrice_contribution, linkPrice_contribution]
  nlinarith [sq_nonneg (x - 1)]

/-- The first link is used to capacity. -/
theorem linkLoad_zero_twoLinkProblem :
    linkLoad 0 (twoLinkProblem.aggregate fun _ ↦ 1) = linkCapacity 0 := by
  norm_num [aggregate_twoLinkProblem, linkLoad, linkCapacity]

/-- The second link has spare capacity. -/
theorem linkLoad_one_twoLinkProblem :
    linkLoad 1 (twoLinkProblem.aggregate fun _ ↦ 1) < linkCapacity 1 := by
  norm_num [aggregate_twoLinkProblem, linkLoad, linkCapacity]

/-- **Two-link network.** The flows `(1, 1)` maximize welfare among the flows meeting both link
capacities. -/
theorem twoLinkProblem_mem_jointWelfareMaximizers :
    (fun _ ↦ (1 : ℝ)) ∈ twoLinkProblem.jointWelfareMaximizers linkLoad linkCapacity :=
  Problem.mem_jointWelfareMaximizers_of_isPriceResponse (lam := linkPrice) (S := univ)
    twoLinkProblem_isPriceResponse
    (fun k ↦ by fin_cases k <;> norm_num [aggregate_twoLinkProblem, linkLoad, linkCapacity])
    (fun k ↦ by fin_cases k <;> norm_num [linkPrice])
    (fun k ↦ by
      fin_cases k <;> norm_num [aggregate_twoLinkProblem, linkLoad, linkCapacity, linkPrice])
    (fun _ _ ↦ trivial) fun _ _ ↦ by simp [twoLinkProblem]

/-- Capacities at which both links bind. -/
def tightLinkCapacity : Fin 2 → ℝ := ![2, 1 / 2]

/-- Link prices that charge both links. -/
def tightLinkPrice : Fin 2 → ℝ := ![1 / 2, 1]

/-- The flows chosen at the prices `tightLinkPrice`. -/
def tightFlow : Fin 2 → ℝ := ![1 / 2, 3 / 2]

/-- Route `0` pays `3 / 2` and route `1` pays `1 / 2` per unit of flow at the prices
`tightLinkPrice`. -/
theorem tightLinkPrice_contribution (i : Fin 2) (q : ℝ) :
    (0 + ∑ k, tightLinkPrice k • linkLoad k) (twoLinkProblem.contribution i q) =
      ![3 / 2, 1 / 2] i * q := by
  fin_cases i
  · simp [tightLinkPrice, linkLoad, twoLinkProblem, Fin.sum_univ_two]
    ring
  · simp [tightLinkPrice, linkLoad, twoLinkProblem, Fin.sum_univ_two]

/-- The operators choose the flows `(1 / 2, 3 / 2)` at the prices `tightLinkPrice`. -/
theorem twoLinkProblem_isPriceResponse_tight :
    twoLinkProblem.IsPriceResponse (0 + ∑ k, tightLinkPrice k • linkLoad k) tightFlow := by
  refine Problem.isPriceResponse_iff.2 fun i ↦ ⟨?_, fun x _ ↦ ?_⟩
  · fin_cases i <;> norm_num [twoLinkProblem, tightFlow]
  change 2 * x - x ^ 2 / 2 -
      (0 + ∑ k, tightLinkPrice k • linkLoad k) (twoLinkProblem.contribution i x) ≤
    2 * tightFlow i - tightFlow i ^ 2 / 2 -
      (0 + ∑ k, tightLinkPrice k • linkLoad k) (twoLinkProblem.contribution i (tightFlow i))
  rw [tightLinkPrice_contribution, tightLinkPrice_contribution]
  fin_cases i <;> norm_num [tightFlow] <;> nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (x - 3 / 2)]

/-- Both links are used to capacity. -/
theorem linkLoad_twoLinkProblem_tightFlow (k : Fin 2) :
    linkLoad k (twoLinkProblem.aggregate tightFlow) = tightLinkCapacity k := by
  fin_cases k <;> norm_num [aggregate_twoLinkProblem, linkLoad, tightLinkCapacity, tightFlow]

/-- **Two binding links.** The flows `(1 / 2, 3 / 2)` maximize welfare among the flows meeting
the capacities `(2, 1 / 2)`. -/
theorem twoLinkProblem_mem_jointWelfareMaximizers_tight :
    tightFlow ∈ twoLinkProblem.jointWelfareMaximizers linkLoad tightLinkCapacity :=
  Problem.mem_jointWelfareMaximizers_of_isPriceResponse (lam := tightLinkPrice) (S := univ)
    twoLinkProblem_isPriceResponse_tight
    (fun k ↦ (linkLoad_twoLinkProblem_tightFlow k).le)
    (fun k ↦ by fin_cases k <;> norm_num [tightLinkPrice])
    (fun k ↦ by rw [linkLoad_twoLinkProblem_tightFlow, sub_self, mul_zero])
    (fun _ _ ↦ trivial) fun _ _ ↦ by simp [twoLinkProblem]

end MathEconLibExamples.Competition.JointCaps
