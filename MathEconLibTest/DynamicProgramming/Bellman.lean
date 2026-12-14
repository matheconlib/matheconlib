/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the finite deterministic Bellman operator. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal Function

variable {S A : Type*} (D : FiniteDecisionProblem S A)

example (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, D.bellman β v s = D.objective β v s a :=
  D.exists_bellman_eq β v s

example (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s) :
    D.objective β v s a ≤ D.bellman β v s :=
  D.objective_le_bellman β v s ha

example (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s)
    (hmax : ∀ b ∈ D.feasible s, D.objective β v s b ≤ D.objective β v s a) :
    D.bellman β v s = D.objective β v s a :=
  D.bellman_eq_of_isMax β v s ha hmax

variable [Fintype S]

example (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.bellman β v - D.bellman β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  D.norm_bellman_sub_le β v w

example (β : ℝ≥0) (hβ : β < 1) : ContractingWith β (D.bellman β) :=
  D.bellman_contractingWith β hβ

example (β : ℝ≥0) (hβ : β < 1) :
    D.bellman β (D.valueFunction β hβ) = D.valueFunction β hβ :=
  D.bellman_valueFunction β hβ

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (hv : D.bellman β v = v) :
    v = D.valueFunction β hβ :=
  D.eq_valueFunction β hβ hv

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - D.valueFunction β hβ‖ ≤ ‖v - D.bellman β v‖ / (1 - (β : ℝ)) :=
  D.norm_sub_valueFunction_le β hβ v

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.valueFunction β hβ‖ ≤
      ‖v - D.bellman β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  D.norm_iterate_sub_valueFunction_le β hβ v n

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (D.bellman β)^[n] v) Filter.atTop
      (nhds (D.valueFunction β hβ)) :=
  D.tendsto_iterate_valueFunction β hβ v

example (β : ℝ≥0) (v : S → ℝ) (s : S) {a b : A}
    (h : D.transition s a = D.transition s b) :
    D.objective β v s a - D.objective β v s b = D.reward s a - D.reward s b :=
  D.objective_sub_of_transition_eq β v s h

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) {δ : ℝ}
    (hr : ∀ x y, (v x - D.bellman β v x) - (v y - D.bellman β v y) ≤ δ)
    (s : S) (a b : A)
    (hg : (β : ℝ) * (δ / (1 - (β : ℝ))) < D.objective β v s a - D.objective β v s b) :
    D.objective β (D.valueFunction β hβ) s b < D.objective β (D.valueFunction β hβ) s a :=
  sub_pos.mp ((sub_pos.mpr hg).trans_le (D.objective_gap_lower_bound β hβ v hr s a b))

/- Sharpness for every discount. The low state is absorbing, and in the high state
one may stay or drop. Both actions pay zero. The approximate advantage of staying
equals the full threshold even though the actions tie at the fixed point. -/
private def dropProblem : FiniteDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun _ _ => 0
  transition := fun s a => s && a

private def highOnly : Bool → ℝ := fun s => if s then 1 else 0

example (β : ℝ≥0) (hβ : β < 1) :
    (∀ s, highOnly s - dropProblem.bellman β highOnly s =
      if s then 1 - (β : ℝ) else 0) ∧
    dropProblem.objective β highOnly true true - dropProblem.objective β highOnly true false =
      (β : ℝ) * ((1 - (β : ℝ)) / (1 - (β : ℝ))) ∧
    dropProblem.objective β (dropProblem.valueFunction β hβ) true true =
      dropProblem.objective β (dropProblem.valueFunction β hβ) true false := by
  have hpos : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (show (β : ℝ) < 1 from hβ)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have h : dropProblem.bellman β highOnly s = dropProblem.objective β highOnly s true := by
      refine dropProblem.bellman_eq_of_isMax β highOnly s (a := true) (Finset.mem_univ _) ?_
      intro b _
      cases s <;> cases b <;>
        simp [FiniteDecisionProblem.objective, dropProblem, highOnly, β.coe_nonneg]
    rw [h]
    cases s <;> simp [FiniteDecisionProblem.objective, dropProblem, highOnly]
  · rw [div_self hpos.ne']
    simp [FiniteDecisionProblem.objective, dropProblem, highOnly]
  · have hzero : dropProblem.bellman β 0 = 0 := by
      funext s
      obtain ⟨a, _, ha⟩ := dropProblem.exists_bellman_eq β 0 s
      rw [ha]
      simp [FiniteDecisionProblem.objective, dropProblem]
    rw [← dropProblem.eq_valueFunction β hβ hzero]
    simp [FiniteDecisionProblem.objective, dropProblem]
