/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.NormNum

/-!
# Equipment replacement: a Bellman fixed point

A good machine operated today earns two and stays good; replacement earns zero
and leaves it good. A bad machine operated today earns zero and remains bad;
replacement costs one and leaves it good. The discount is one half.
We verify the exact Bellman solution at one half and certify the same greedy rule
throughout the discount interval [2/5, 4/7].
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.EquipmentReplacement

/-- State true is good; action true replaces the machine. -/
def replacement : FiniteDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun s a => match s, a with
    | true, false => 2
    | true, true => 0
    | false, false => 0
    | false, true => -1
  transition := fun s a => s || a

def candidate : Bool → ℝ := fun s => if s then 4 else 1

theorem candidate_fixed : replacement.bellman (1 / 2) candidate = candidate := by
  funext s
  cases s
  · calc
      replacement.bellman (1 / 2) candidate false =
          replacement.objective (1 / 2) candidate false true := by
        apply replacement.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;> norm_num [FiniteDecisionProblem.objective, replacement, candidate]
      _ = candidate false := by
        norm_num [FiniteDecisionProblem.objective, replacement, candidate]
  · calc
      replacement.bellman (1 / 2) candidate true =
          replacement.objective (1 / 2) candidate true false := by
        apply replacement.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;> norm_num [FiniteDecisionProblem.objective, replacement, candidate]
      _ = candidate true := by
        norm_num [FiniteDecisionProblem.objective, replacement, candidate]

theorem valueFunction_eq_candidate :
    replacement.valueFunction (1 / 2) (by norm_num) = candidate :=
  (replacement.eq_valueFunction (1 / 2) (by norm_num) candidate_fixed).symm

/-- Zero discount reduces the bad-state decision to immediate reward, irrespective
of the supplied continuation function. -/
theorem zero_discount_bad (v : Bool → ℝ) :
    replacement.bellman 0 v false = 0 := by
  calc
    replacement.bellman 0 v false = replacement.objective 0 v false false := by
      apply replacement.bellman_eq_of_isMax
      · exact Finset.mem_univ _
      · intro b _
        cases b <;> norm_num [FiniteDecisionProblem.objective, replacement]
    _ = 0 := by norm_num [FiniteDecisionProblem.objective, replacement]

/-- A restricted menu prevents a high-reward infeasible action from entering
the Bellman maximum. -/
def restricted : FiniteDecisionProblem Bool Bool where
  feasible := fun _ => {false}
  feasible_nonempty := fun _ => ⟨false, by simp⟩
  reward := fun _ a => if a then 100 else 2
  transition := fun s _ => s

theorem infeasible_reward_excluded (v : Bool → ℝ) :
    restricted.bellman 0 v true = 2 := by
  calc
    restricted.bellman 0 v true = restricted.objective 0 v true false := by
      apply restricted.bellman_eq_of_isMax
      · simp [restricted]
      · intro b hb
        have hb' : b = false := by simpa [restricted] using hb
        subst b
        exact le_rfl
    _ = 2 := by norm_num [FiniteDecisionProblem.objective, restricted]

section DiscountInterval

open MathEconLib.Probability StochasticBellman NNReal

private noncomputable def intervalModel : Model Bool Bool := ofDeterministic replacement

private noncomputable def trial (s : Bool) : ℝ := if s then 3 / 2 else 0

private theorem intervalRowBound : RowBound intervalModel 1 := by
  intro i j _ a _ b _
  cases i <;> cases j <;> cases a <;> cases b <;>
    norm_num [tv, intervalModel, ofDeterministic, replacement, Fintype.sum_bool, FinDist.pure_pmf]

private theorem trialBellman (s : Bool) :
    bellman intervalModel 1 trial s = if s then 7 / 2 else 1 / 2 := by
  rw [show intervalModel = ofDeterministic replacement from rfl, bellman_ofDeterministic]
  rw [replacement.bellman_eq_of_isMax 1 trial s (a := !s)
    (by simp [replacement]) (by intro b _; cases s <;> cases b <;>
      norm_num [FiniteDecisionProblem.objective, replacement, trial])]
  cases s <;> norm_num [FiniteDecisionProblem.objective, replacement, trial]

private theorem trial_endpoint (t : ℝ) (ht : t = 2 / 5 ∨ t = 4 / 7) (s b : Bool) :
    MarginTest intervalModel trial 1 t s (!s) b 0 := by
  intro i j
  simp only [defect, trialBellman, gap, score]
  simp only [intervalModel, ofDeterministic, FinDist.expect_pure]
  rcases ht with rfl | rfl <;> cases s <;> cases b <;> cases i <;> cases j <;>
    norm_num [tv, replacement, trial, Fintype.sum_bool, FinDist.pure_pmf]

/-- Operating in the good state and replacing in the bad state is greedy at
every discount in [2/5, 4/7]. The endpoint tests use trial values 3/2 and 0. -/
theorem policy_on_discount_interval (β : ℝ≥0) (hl : 2 / 5 ≤ β) (hu : β ≤ 4 / 7)
    (s : Bool) :
    replacement.objective β (replacement.valueFunction β (hu.trans_lt (by norm_num))) s (!s) =
      replacement.valueFunction β (hu.trans_lt (by norm_num)) s := by
  have hPolicy := discounted_interval_policy intervalModel β zero_le_one intervalRowBound
    (by norm_num : (2 / 5 : ℝ≥0) < 4 / 7) (by norm_num) (by norm_num)
    trial (fun s => !s) (by intro s; simp [intervalModel, ofDeterministic, replacement])
    (fun s b _ => trial_endpoint _ (Or.inl (by norm_num)) s b)
    (fun s b _ => trial_endpoint _ (Or.inr (by norm_num)) s b) hl hu
  have hValue := valueFunction_ofDeterministic β replacement (hu.trans_lt (by norm_num))
  have hPoint := congrFun hPolicy s
  change policyStep intervalModel β (fun s => !s)
    (valueFunction (ofDeterministic replacement) β _) s =
      valueFunction (ofDeterministic replacement) β _ s at hPoint
  rw [hValue] at hPoint
  simpa only [policyStep, score, intervalModel, ofDeterministic, FinDist.expect_pure,
    FiniteDecisionProblem.objective] using hPoint

end DiscountInterval

end MathEconLib.DynamicProgramming.EquipmentReplacement
