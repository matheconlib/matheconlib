/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Verification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equipment replacement: from a Bellman certificate to lifetime payoffs

A good machine operated today earns two and stays good; replacement earns zero
and leaves it good. A bad machine operated today earns zero and remains bad;
replacement costs one and leaves it good. At discount one half, operating a
good machine and replacing a bad one attains payoffs of four and one,
respectively, and dominates every feasible deterministic plan.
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

/-- Two Bellman updates from zero give 3 for a good machine and 0 for a bad one. -/
def secondIterate : Bool → ℝ := fun s => if s then 3 else 0

theorem secondIterate_eq :
    replacement.bellman (1 / 2) (replacement.bellman (1 / 2) 0) = secondIterate := by
  have h (v : Bool → ℝ) (hv : v true ≤ 2) (hz : v false = 0) (s : Bool) :
      replacement.bellman (1 / 2) v s = replacement.objective (1 / 2) v s false := by
    refine replacement.bellman_eq_of_isMax _ _ _ (a := false) (Finset.mem_univ _) ?_
    intro b _
    cases s <;> cases b <;>
      norm_num [FiniteDecisionProblem.objective, replacement, hz]
    linarith
  have h₀ (s : Bool) := h 0 (by norm_num) rfl s
  funext s
  rw [h (replacement.bellman (1 / 2) 0)
    (by rw [h₀]; norm_num [FiniteDecisionProblem.objective, replacement])
    (by rw [h₀]; norm_num [FiniteDecisionProblem.objective, replacement]) s]
  unfold FiniteDecisionProblem.objective
  rw [h₀]
  cases s <;> norm_num [FiniteDecisionProblem.objective, replacement, secondIterate]

/-- The residual is nonzero but constant across states. -/
theorem secondIterate_residual (s : Bool) :
    secondIterate s - replacement.bellman (1 / 2) secondIterate s = -(1 / 2 : ℝ) := by
  have h : replacement.bellman (1 / 2) secondIterate s =
      replacement.objective (1 / 2) secondIterate s (!s) := by
    refine replacement.bellman_eq_of_isMax _ _ _ (a := !s) (Finset.mem_univ _) ?_
    intro b _
    cases s <;> cases b <;>
      norm_num [FiniteDecisionProblem.objective, replacement, secondIterate]
  rw [h]
  cases s <;> norm_num [FiniteDecisionProblem.objective, replacement, secondIterate]

/-- Operate a good machine and replace a bad one. The certificate uses no exact solution. -/
theorem secondIterate_policy (s : Bool) :
    replacement.valueFunction (1 / 2) (by norm_num) s =
      replacement.objective (1 / 2) (replacement.valueFunction (1 / 2) (by norm_num)) s (!s) := by
  refine replacement.valueFunction_eq_objective_of_gap _ _ secondIterate (δ := 0) ?hr s
    (a := !s) (Finset.mem_univ _) ?hg
  case hg =>
    intro b _
    cases s
    · right
      cases b <;> norm_num [FiniteDecisionProblem.objective, replacement, secondIterate]
    · left
      cases b <;> norm_num [replacement]
  case hr =>
    intro x y
    simp only [secondIterate_residual, sub_self, le_refl]

/-- At the second iterate the chosen action strictly beats every distinct rival. -/
theorem secondIterate_strict (s b : Bool) (hb : b ≠ (!s)) :
    replacement.objective (1 / 2) (replacement.valueFunction (1 / 2) (by norm_num)) s b <
      replacement.objective (1 / 2) (replacement.valueFunction (1 / 2) (by norm_num)) s (!s) := by
  have hr (x y : Bool) :
      (secondIterate x - replacement.bellman (1 / 2) secondIterate x) -
      (secondIterate y - replacement.bellman (1 / 2) secondIterate y) ≤ 0 := by
    simp only [secondIterate_residual, sub_self, le_refl]
  apply sub_pos.mp
  refine lt_of_lt_of_le ?_ (replacement.objective_gap_lower_bound (1 / 2) (by norm_num)
    secondIterate hr s (!s) b)
  cases s <;> cases b <;> first
    | exact (hb rfl).elim
    | norm_num [FiniteDecisionProblem.objective, replacement, secondIterate]

/-- Operating in the good state and replacing in the bad state attains the
optimal lifetime payoff from either initial state. -/
theorem replacement_lifetime_payoff (s : Bool) :
    replacement.discountedPayoff (1 / 2) s (replacement.stationaryPlan Bool.not s) =
      candidate s := by
  rw [← congrFun valueFunction_eq_candidate s]
  exact replacement.discountedPayoff_stationaryPlan_eq_valueFunction (1 / 2) (by norm_num)
    (fun _ ↦ Finset.mem_univ _) secondIterate_policy s

/-- The same stationary rule dominates every feasible deterministic plan,
including plans that choose different actions on return visits to a state. -/
theorem replacement_lifetime_optimal (s : Bool) {π : ℕ → Bool}
    (hπ : replacement.IsFeasiblePlan s π) :
    replacement.discountedPayoff (1 / 2) s π ≤
      replacement.discountedPayoff (1 / 2) s (replacement.stationaryPlan Bool.not s) := by
  rw [replacement_lifetime_payoff, ← congrFun valueFunction_eq_candidate s]
  exact replacement.discountedPayoff_le_valueFunction (1 / 2) (by norm_num) hπ

private def costTwo : FiniteDecisionProblem Bool Bool :=
  { replacement with
    reward := fun s a ↦ if !s && a then -2 else replacement.reward s a }

private def costTwoValue (s : Bool) : ℝ := if s then 4 else 0

private theorem costTwo_objective (s a : Bool) :
    costTwo.objective (1 / 2) costTwoValue s a = if s then (if a then 2 else 4) else 0 := by
  cases s <;> cases a <;>
    norm_num [costTwo, replacement, costTwoValue, FiniteDecisionProblem.objective]

-- At cost two, either action in the bad state attains the optimal lifetime payoff.
example (σ : Bool → Bool) (hσ : σ true = false) (s : Bool) :
    costTwo.discountedPayoff (1 / 2) s (costTwo.stationaryPlan σ s) = costTwoValue s := by
  have hgreedy (x : Bool) : costTwoValue x = costTwo.objective (1 / 2) costTwoValue x (σ x) := by
    rw [costTwo_objective]
    cases x <;> simp [costTwoValue, hσ]
  have hfixed : costTwo.bellman (1 / 2) costTwoValue = costTwoValue := by
    funext x
    rw [hgreedy x]
    apply costTwo.bellman_eq_of_isMax _ _ _ (Finset.mem_univ _)
    intro a _
    rw [costTwo_objective, costTwo_objective]
    cases x <;> cases a <;> norm_num [hσ]
  have hv := costTwo.eq_valueFunction (1 / 2) (by norm_num) hfixed
  rw [hv]
  exact costTwo.discountedPayoff_stationaryPlan_eq_valueFunction (1 / 2) (by norm_num)
    (fun _ ↦ Finset.mem_univ _) (by simpa only [hv] using hgreedy) s

-- Operating a good machine forever at unit discount rules out a finite Bellman value.
example (v : Bool → ℝ) : replacement.bellman 1 v ≠ v := by
  intro hv
  have h := replacement.objective_le_bellman 1 v true (a := false) (Finset.mem_univ _)
  rw [hv] at h
  norm_num [FiniteDecisionProblem.objective, replacement] at h

end MathEconLib.DynamicProgramming.EquipmentReplacement
