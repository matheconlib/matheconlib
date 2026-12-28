/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.Pandora
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Independent and pairwise-independent Pandora regression checks -/

@[expose] public section

noncomputable section

namespace MathEconLib.Pandora.Regression

open Probability Finset

private lemma average (f : Bool × Bool → ℝ) :
    FinDist.uniform.expect f =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  simp [FinDist.expect_eq_sum, smul_eq_mul, Fintype.sum_prod_type]
  ring

namespace IndependentTwo

/-- Two independent fair binary prizes. -/
def prizes (u : Bool × Bool) (i : Bool) : ℝ :=
  if (if i then u.2 else u.1) then 2 else 0

theorem independent : Independent FinDist.uniform prizes := by
  intro i f g hg
  cases i
  · have h₀ := hg (false, false) (true, false) (by
      intro j hj
      cases j <;> simp_all [prizes])
    have h₁ := hg (false, true) (true, true) (by
      intro j hj
      cases j <;> simp_all [prizes])
    rw [average, average, average]
    simp [prizes, h₀, h₁]
    ring
  · have h₀ := hg (false, false) (false, true) (by
      intro j hj
      cases j <;> simp_all [prizes])
    have h₁ := hg (true, false) (true, true) (by
      intro j hj
      cases j <;> simp_all [prizes])
    rw [average, average, average]
    simp [prizes, h₀, h₁]
    ring

theorem reservations (i : Bool) :
    FinDist.uniform.expect (fun u ↦ excess (prizes u) (fun _ ↦ 1) i) = 1 / 2 := by
  rw [average]
  cases i <;> norm_num [prizes, excess, max_def]

private lemma covered_value (u : Bool × Bool) :
    covered univ 0 (prizes u) (fun _ ↦ 1) = if u.1 || u.2 then 1 else 0 := by
  rcases u with ⟨b, c⟩
  apply le_antisymm
  · rw [covered_le_iff]
    constructor
    · cases b <;> cases c <;> norm_num
    · intro i _
      cases b <;> cases c <;> cases i <;> norm_num [prizes, min_def]
  · have h := (covered_le_iff univ 0 (prizes (b, c)) (fun _ ↦ 1) _).mp le_rfl
    cases b <;> cases c
    · simpa using h.1
    · simpa [prizes] using h.2 true (mem_univ _)
    · simpa [prizes] using h.2 false (mem_univ _)
    · simpa [prizes] using h.2 false (mem_univ _)

theorem covered_expect :
    FinDist.uniform.expect (fun u ↦ covered univ 0 (prizes u) (fun _ ↦ 1)) = 3 / 4 := by
  simp_rw [covered_value]
  rw [average]
  norm_num

/-- Positive control: the actual rule attains the covered expectation for independent prizes. -/
theorem rule_value :
    FinDist.uniform.expect (fun u ↦ payoff (rule (fun _ ↦ 1)) univ 0
      (fun _ ↦ 1 / 2) (prizes u)) = 3 / 4 :=
  (expected_eq univ 0 _ _ _ _ independent reservations).trans covered_expect

/-- The named optimality theorem applies to every history-dependent policy, not just the rule. -/
theorem any_policy_le (p : Policy Bool) :
    FinDist.uniform.expect (fun u ↦ payoff p univ 0 (fun _ ↦ 1 / 2) (prizes u)) ≤ 3 / 4 :=
  (optimal p univ 0 _ _ _ _ independent reservations).trans_eq rule_value

end IndependentTwo

namespace PairwiseThree

/-- Three binary prizes from two fair coins and their parity. -/
def prizes (u : Bool × Bool) (i : Fin 3) : ℝ :=
  if (if i = 0 then u.1 else if i = 1 then u.2 else Bool.xor u.1 u.2) then 2 else 0

/-- Every two distinct prize coordinates are independent in the full test-function sense. -/
theorem pairwise (i j : Fin 3) (hne : i ≠ j) (f g : ℝ → ℝ) :
    FinDist.uniform.expect (fun u ↦ f (prizes u i) * g (prizes u j)) =
      FinDist.uniform.expect (fun u ↦ f (prizes u i)) *
      FinDist.uniform.expect (fun u ↦ g (prizes u j)) := by
  rw [average, average, average]
  fin_cases i <;> fin_cases j
  all_goals try exact (hne rfl).elim
  all_goals
    norm_num [prizes]
    ring

theorem reservations (i : Fin 3) :
    FinDist.uniform.expect (fun u ↦ excess (prizes u) (fun _ ↦ 1) i) = 1 / 2 := by
  rw [average]
  fin_cases i <;> norm_num [prizes, excess, max_def]

private lemma prize_values (u : Bool × Bool) (i : Fin 3) :
    prizes u i = 0 ∨ prizes u i = 2 := by
  rcases u with ⟨a, b⟩
  cases a <;> cases b <;> fin_cases i <;> norm_num [prizes]

private lemma zero_of_two_misses (u : Bool × Bool) (i j : Fin 3) (hne : i ≠ j)
    (hi : prizes u i = 0) (hj : prizes u j = 0) (k : Fin 3) : prizes u k = 0 := by
  rcases u with ⟨a, b⟩
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [prizes]

private lemma opens (s : Finset (Fin 3)) (hs : s.Nonempty) (h : List (Fin 3 × ℝ)) :
    ∃ i, rule (fun _ ↦ 1) s 0 h = some i := by
  cases he : rule (fun _ ↦ 1) s 0 h with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨j, hj⟩ := hs
    exact False.elim (one_pos.not_ge ((rule_none ..).mp he j hj))

/-- Stop after the second inspection, even after two misses. -/
def twice : Policy (Fin 3) := fun s a h ↦
  if h.length < 2 then rule (fun _ ↦ 1) s a h else none

private lemma rule_cases (i : {i : Fin 3 // i ∈ (univ : Finset (Fin 3))})
    (hi : rule (fun _ ↦ 1) univ 0 [] = some i)
    (j : {j : Fin 3 // j ∈ (univ : Finset (Fin 3)).erase i.val})
    (hj : rule (fun _ ↦ 1) (univ.erase i.val) 0 [(i.val, 0)] = some j)
    (k : {k : Fin 3 // k ∈ ((univ : Finset (Fin 3)).erase i.val).erase j.val})
    (hk : rule (fun _ ↦ 1) ((univ.erase i.val).erase j.val) 0
      [(j.val, 0), (i.val, 0)] = some k) (u : Bool × Bool) :
    payoff (rule (fun _ ↦ 1)) univ 0 (fun _ ↦ 1 / 2) (prizes u) =
      if prizes u i = 2 then 3 / 2 else if prizes u j = 2 then 1 else -3 / 2 := by
  have hc : (univ : Finset (Fin 3)).card = 3 := by decide
  have hne : i.val ≠ j.val := (mem_erase.mp j.property).1.symm
  rw [payoff, hc, step_net _ _ _ _ _ _ _ i hi]
  rcases prize_values u i with h₀ | h₂
  · simp only [h₀, show (0 : ℝ) ≠ 2 by norm_num, ite_false, max_self]
    rw [step_net _ _ _ _ _ _ _ j hj]
    rcases prize_values u j with h₁ | h₃
    · simp only [h₁, show (0 : ℝ) ≠ 2 by norm_num, ite_false, max_self]
      rw [step_net _ _ _ _ _ _ _ k hk]
      rw [zero_of_two_misses u i j hne h₀ h₁ k]
      norm_num [net, run]
    · have stop := stop_after_hit (prizes u) _ _ _ _ j hj (by norm_num [h₃])
      simp only [h₃, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)] at stop
      norm_num [h₃, stop, run, net, max_def]
  · have stop := stop_after_hit (prizes u) _ _ _ _ i hi (by norm_num [h₂])
    simp only [h₂, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)] at stop
    norm_num [h₂, stop, run, net, max_def]

private lemma twice_cases (i : {i : Fin 3 // i ∈ (univ : Finset (Fin 3))})
    (hi : rule (fun _ ↦ 1) univ 0 [] = some i)
    (j : {j : Fin 3 // j ∈ (univ : Finset (Fin 3)).erase i.val})
    (hj : rule (fun _ ↦ 1) (univ.erase i.val) 0 [(i.val, 0)] = some j)
    (u : Bool × Bool) :
    payoff twice univ 0 (fun _ ↦ 1 / 2) (prizes u) =
      if prizes u i = 2 then 3 / 2 else if prizes u j = 2 then 1 else -1 := by
  have hc : (univ : Finset (Fin 3)).card = 3 := by decide
  have hfirst : twice univ 0 [] = some i := hi
  have hsecond : twice (univ.erase i.val) 0 [(i.val, 0)] = some j := hj
  rw [payoff, hc, step_net _ _ _ _ _ _ _ i hfirst]
  rcases prize_values u i with h₀ | h₂
  · simp only [h₀, show (0 : ℝ) ≠ 2 by norm_num, ite_false, max_self]
    rw [step_net _ _ _ _ _ _ _ j hsecond]
    rcases prize_values u j with h₁ | h₃
    · norm_num [h₁, net, run, twice, max_def]
    · norm_num [h₃, net, run, twice, max_def]
  · have stop := stop_after_hit (prizes u) _ _ _ _ i hi (by norm_num [h₂])
    simp only [h₂, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)] at stop
    norm_num [h₂, stop, net, run, twice, max_def]

private lemma case_average (i j : Fin 3) (hne : i ≠ j) (r : ℝ) :
    FinDist.uniform.expect (fun u ↦ if prizes u i = 2 then 3 / 2 else
      if prizes u j = 2 then 1 else r) = 1 + r / 4 := by
  rw [average]
  fin_cases i <;> fin_cases j
  all_goals try exact (hne rfl).elim
  all_goals
    norm_num [prizes]
    ring

/-- The actual rule, including arbitrary tie breaking, has strictly suboptimal expectation. -/
theorem rule_value :
    FinDist.uniform.expect (fun u ↦ payoff (rule (fun _ ↦ 1)) univ 0
      (fun _ ↦ 1 / 2) (prizes u)) = 5 / 8 := by
  obtain ⟨i, hi⟩ := opens univ univ_nonempty []
  have hs : (univ.erase i.val).Nonempty := by
    rw [← card_pos, card_erase_of_mem i.property]
    decide
  obtain ⟨j, hj⟩ := opens _ hs [(i.val, 0)]
  have ht : ((univ.erase i.val).erase j.val).Nonempty := by
    rw [← card_pos, card_erase_of_mem j.property, card_erase_of_mem i.property]
    decide
  obtain ⟨k, hk⟩ := opens _ ht [(j.val, 0), (i.val, 0)]
  simp_rw [rule_cases i hi j hj k hk]
  rw [case_average i j (mem_erase.mp j.property).1.symm]
  norm_num

theorem twice_value :
    FinDist.uniform.expect (fun u ↦ payoff twice univ 0 (fun _ ↦ 1 / 2) (prizes u)) = 3 / 4 := by
  obtain ⟨i, hi⟩ := opens univ univ_nonempty []
  have hs : (univ.erase i.val).Nonempty := by
    rw [← card_pos, card_erase_of_mem i.property]
    decide
  obtain ⟨j, hj⟩ := opens _ hs [(i.val, 0)]
  simp_rw [twice_cases i hi j hj]
  rw [case_average i j (mem_erase.mp j.property).1.symm]
  norm_num

/-- Joint independence cannot be replaced by pairwise independence in the optimality theorem. -/
theorem strictly_suboptimal :
    FinDist.uniform.expect (fun u ↦ payoff (rule (fun _ ↦ 1)) univ 0
      (fun _ ↦ 1 / 2) (prizes u)) <
      FinDist.uniform.expect (fun u ↦ payoff twice univ 0 (fun _ ↦ 1 / 2) (prizes u)) := by
  rw [rule_value, twice_value]
  norm_num

theorem not_jointly_independent : ¬ Independent FinDist.uniform prizes := by
  intro h
  exact (not_lt_of_ge (optimal twice univ 0 _ _ _ _ h reservations)) strictly_suboptimal

end PairwiseThree

end MathEconLib.Pandora.Regression
