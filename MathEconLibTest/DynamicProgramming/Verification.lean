/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! Signature pins and payoff regressions for finite deterministic decision problems. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming Function NNReal

section Signatures

variable {S A : Type*} (D : FiniteDecisionProblem S A)

example (s₀ : S) (π : ℕ → A) : D.planState s₀ π 0 = s₀ := rfl

example (s₀ : S) (π : ℕ → A) (n : ℕ) :
    D.planState s₀ π (n + 1) = D.transition (D.planState s₀ π n) (π n) := rfl

example (s₀ : S) (π : ℕ → A) :
    D.IsFeasiblePlan s₀ π ↔ ∀ n, π n ∈ D.feasible (D.planState s₀ π n) := Iff.rfl

example (β : ℝ≥0) (s₀ : S) (π : ℕ → A) :
    D.discountedPayoff β s₀ π =
      ∑' n, (β : ℝ) ^ n * D.reward (D.planState s₀ π n) (π n) := rfl

example (σ : S → A) (s₀ : S) (n : ℕ) :
    D.stationaryPlan σ s₀ n = σ ((fun s ↦ D.transition s (σ s))^[n] s₀) := rfl

example (σ : S → A) (s₀ : S) (n : ℕ) :
    D.planState s₀ (D.stationaryPlan σ s₀) n = (fun s ↦ D.transition s (σ s))^[n] s₀ :=
  D.planState_stationaryPlan σ s₀ n

example {σ : S → A} (hσ : ∀ s, σ s ∈ D.feasible s) (s₀ : S) :
    D.IsFeasiblePlan s₀ (D.stationaryPlan σ s₀) :=
  D.isFeasiblePlan_stationaryPlan hσ s₀

example [Finite S] (β : ℝ≥0) (hβ : β < 1) {s₀ : S} {π : ℕ → A}
    (hπ : D.IsFeasiblePlan s₀ π) :
    Summable (fun n ↦ (β : ℝ) ^ n * D.reward (D.planState s₀ π n) (π n)) :=
  D.summable_discountedReward β hβ hπ

variable [Fintype S]

example (β : ℝ≥0) (hβ : β < 1) {s₀ : S} {π : ℕ → A} (hπ : D.IsFeasiblePlan s₀ π) :
    D.discountedPayoff β s₀ π ≤ D.valueFunction β hβ s₀ :=
  D.discountedPayoff_le_valueFunction β hβ hπ

example (β : ℝ≥0) (hβ : β < 1) {σ : S → A} (hσ : ∀ s, σ s ∈ D.feasible s)
    (hgreedy : ∀ s, D.valueFunction β hβ s = D.objective β (D.valueFunction β hβ) s (σ s))
    (s₀ : S) :
    D.discountedPayoff β s₀ (D.stationaryPlan σ s₀) = D.valueFunction β hβ s₀ :=
  D.discountedPayoff_stationaryPlan_eq_valueFunction β hβ hσ hgreedy s₀

example (β : ℝ≥0) (hβ : β < 1) :
    ∃ σ : S → A, (∀ s, σ s ∈ D.feasible s) ∧
      ∀ s, D.discountedPayoff β s (D.stationaryPlan σ s) = D.valueFunction β hβ s :=
  D.exists_stationaryPlan_attains β hβ

example (β : ℝ≥0) (hβ : β < 1) (s₀ : S) :
    IsGreatest {p : ℝ | ∃ π : ℕ → A,
      D.IsFeasiblePlan s₀ π ∧ D.discountedPayoff β s₀ π = p}
      (D.valueFunction β hβ s₀) :=
  D.isGreatest_discountedPayoff β hβ s₀

end Signatures

private noncomputable def negativeProblem : FiniteDecisionProblem Unit ℕ where
  feasible := fun _ ↦ {0}
  feasible_nonempty := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
  reward := fun _ a ↦ if a = 0 then -1 else a
  transition := fun _ _ ↦ ()

example (M : ℝ) : ∃ a ∉ negativeProblem.feasible (), M < negativeProblem.reward () a := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n.succ, by simp [negativeProblem], ?_⟩
  simpa [negativeProblem] using hn.trans (show (n : ℝ) < n + 1 by simp)

private theorem negativeProblem_feasible_reward {π : ℕ → ℕ}
    (hπ : negativeProblem.IsFeasiblePlan () π) (n : ℕ) :
    negativeProblem.reward (negativeProblem.planState () π n) (π n) = -1 := by
  have hzero : π n = 0 := Finset.mem_singleton.mp (hπ n)
  simp [negativeProblem, hzero]

private theorem negativeProblem_payoff_half {π : ℕ → ℕ}
    (hπ : negativeProblem.IsFeasiblePlan () π) :
    negativeProblem.discountedPayoff (1 / 2) () π = -2 := by
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  unfold FiniteDecisionProblem.discountedPayoff
  simp_rw [negativeProblem_feasible_reward hπ, hcoe, mul_neg_one]
  simpa only [tsum_geometric_two] using
    (tsum_neg (L := .unconditional ℕ) (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n))

example : negativeProblem.valueFunction (1 / 2) (by norm_num) () = -2 := by
  obtain ⟨π, hπ, hp⟩ :=
    (negativeProblem.isGreatest_discountedPayoff (1 / 2) (by norm_num) ()).1
  exact hp.symm.trans (negativeProblem_payoff_half hπ)

private theorem negativeProblem_payoff_zero (π : ℕ → ℕ) :
    negativeProblem.discountedPayoff 0 () π = negativeProblem.reward () (π 0) := by
  unfold FiniteDecisionProblem.discountedPayoff
  rw [tsum_eq_single 0]
  · simp [FiniteDecisionProblem.planState]
  · intro n hn
    simp [zero_pow hn]

example : negativeProblem.valueFunction 0 zero_lt_one () = -1 := by
  obtain ⟨π, hπ, hp⟩ := (negativeProblem.isGreatest_discountedPayoff 0 zero_lt_one ()).1
  calc
    _ = negativeProblem.discountedPayoff 0 () π := hp.symm
    _ = -1 := (negativeProblem_payoff_zero π).trans (negativeProblem_feasible_reward hπ 0)
