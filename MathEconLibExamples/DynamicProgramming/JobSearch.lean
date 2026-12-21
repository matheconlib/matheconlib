/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.OptimalStopping
import Mathlib.Tactic.NormNum

/-!
# Job search with two equiprobable wages

Flow wages are zero and two. Accepting locks in the wage forever, so at a
discount of one half the exit payments are zero and four. Waiting pays zero.
The reservation flow wage is two thirds, below the least accepted offer.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.OptimalStopping NNReal

namespace MathEconLibExamples.DynamicProgramming.JobSearch

/-- Independent fair draw of a low or high offer. -/
def offers : FinDist Bool :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure false) (FinDist.pure true)

/-- The worker receives the capitalized wage on acceptance. -/
def job := iid offers 0 (fun high ↦ if high then 4 else 0)

/-- Candidate values at low and high wages respectively. -/
def candidate (high : Bool) : ℝ := if high then 4 else 4 / 3

theorem discount_lt : (1 / 2 : ℝ≥0) < 1 := by norm_num

private theorem mean : offers.expect candidate = 8 / 3 := by
  rw [offers, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
  norm_num [candidate, smul_eq_mul]

private theorem wait_eq (s : Bool) : waitValue job (1 / 2) candidate s = 4 / 3 := by
  unfold waitValue
  change 0 + ((1 / 2 : ℝ≥0) : ℝ) * offers.expect candidate = _
  rw [mean]
  norm_num

/-- The reservation wage converts the continuation value to a flow. -/
theorem reservation_wage (s : Bool) :
    (1 - (1 / 2 : ℝ)) * waitValue job (1 / 2) candidate s = 2 / 3 := by
  rw [wait_eq]
  norm_num

theorem value_eq : valueFunction job (1 / 2) discount_lt = candidate := by
  symm
  apply (contracts job (1 / 2) discount_lt).fixedPoint_unique
  funext s
  rw [bellman, wait_eq]
  cases s <;> norm_num [job, iid, candidate, max_def]

theorem accept_high : stopOnTies job (1 / 2) candidate = id := by
  funext s
  rw [stopOnTies, wait_eq]
  cases s <;> norm_num [job, iid]

/-- Accepting precisely the high offer dominates every stationary rule. -/
theorem best (π : Bool → Bool) :
    policyValue job (1 / 2) discount_lt π ≤ policyValue job (1 / 2) discount_lt id := by
  have opt := stopOnTies_isOptimal job (1 / 2) discount_lt
  rw [value_eq, accept_high] at opt
  exact opt π

/-- The lowest accepted offer pays two per period, above the reservation wage. -/
theorem least_accepted_wage :
    IsLeast ((fun high : Bool ↦ if high then (2 : ℝ) else 0) ''
      {s | stopOnTies job (1 / 2) (valueFunction job (1 / 2) discount_lt) s = true}) 2 := by
  rw [value_eq, accept_high]
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change s = true at hs
  subst s
  exact le_rfl

/-- At zero discount a greedy rule attains the Bellman value at a supplied fixed point. -/
private theorem attains (M : Model Bool) (v : Bool → ℝ) (hv : bellman M 0 v = v)
    (π : Bool → Bool) (hπ : IsGreedy M 0 π v) :
    policyValue M 0 (by norm_num) π = valueFunction M 0 (by norm_num) := by
  apply (policyValue_eq_valueFunction_iff_isGreedy M 0 (by norm_num) π).mpr
  have he : v = valueFunction M 0 (by norm_num) :=
    (contracts M 0 (by norm_num)).fixedPoint_unique hv
  rw [← he]
  exact hπ

-- At zero discount, accepting and waiting both attain a zero payoff on a tie.
example : IsGreedy (iid offers 0 (fun _ ↦ 0)) 0 (fun _ ↦ false) 0 ∧
    stopOnTies (iid offers 0 (fun _ ↦ 0)) 0 0 = (fun _ ↦ true) := by
  constructor <;> funext s <;> simp [policyStep, bellman, waitValue, stopOnTies, iid]

example : policyValue (iid offers 0 (fun _ ↦ 0)) 0 (by norm_num) (fun _ ↦ false) =
    valueFunction (iid offers 0 (fun _ ↦ 0)) 0 (by norm_num) := by
  apply attains _ 0
  · funext s
    simp [bellman, waitValue, iid]
  · funext s
    simp [policyStep, bellman, waitValue, iid]

-- A waiting subsidy above all exit payoffs can make the stopping region empty.
example : {s | stopOnTies (iid offers 5 (fun high ↦ if high then 4 else 0)) 0 0 s = true} =
    ∅ := by
  ext s
  cases s <;> norm_num [stopOnTies, waitValue, iid]

example : policyValue (iid offers 5 (fun high ↦ if high then 4 else 0)) 0
    (by norm_num) (fun _ ↦ false) =
    valueFunction (iid offers 5 (fun high ↦ if high then 4 else 0)) 0 (by norm_num) := by
  apply attains _ (fun _ ↦ 5)
  · funext s
    cases s <;> norm_num [bellman, waitValue, iid, max_def]
  · funext s
    cases s <;> norm_num [policyStep, bellman, waitValue, iid, max_def]

end MathEconLibExamples.DynamicProgramming.JobSearch
