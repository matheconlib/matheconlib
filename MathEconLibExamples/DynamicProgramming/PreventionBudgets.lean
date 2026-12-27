/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Optimization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing recurring prevention under overlapping hard budgets

A trial continuation table need not evaluate the proposed policy exactly. An upper bound on
priced action scores and a lower bound on the chosen scores give a discounted welfare guarantee.
Both are measured relative to the same table, so a common shift in residuals cancels.

For additive joint scores the priced maximization separates by project even when several
resources are used at once. The triangle example shows why a positive certificate gap alone
does not imply the incumbent could be improved.
-/

@[expose] public section

noncomputable section

open MathEconLib.Optimization MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.Examples.PreventionBudgets

variable {S A R I : Type*} [Fintype S] [Fintype R]

private theorem comparison (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (f g : S → ℝ) (c : ℝ)
    (step : ∀ s, ∃ a, f s - g s ≤ c + (β : ℝ) *
      ((M.row s a).expect f - (M.row s a).expect g)) (x : S) :
    f x - g x ≤ c / (1 - (β : ℝ)) := by
  let d := fun s ↦ f s - g s
  obtain ⟨s, _, hm⟩ := Finset.univ.exists_max_image d ⟨x, Finset.mem_univ _⟩
  obtain ⟨a, ha⟩ := step s
  have he : (M.row s a).expect f - (M.row s a).expect g ≤ d s := by
    rw [← MathEconLib.Probability.FinDist.expect_sub]
    exact ((M.row s a).expect_mono d (fun _ ↦ d s) (fun i ↦ hm i (Finset.mem_univ _))).trans_eq
      ((M.row s a).expect_const _)
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  refine (hm x (Finset.mem_univ _)).trans ((le_div_iff₀ (sub_pos.mpr hb)).mpr ?_)
  have hd : d s = f s - g s := rfl
  linarith only [hd, ha, mul_le_mul_of_nonneg_left he β.coe_nonneg]

/-- A statewise price certificate for a feasible policy. J evaluates the policy and v is
an arbitrary trial table. The residual tests only use v. Prices can vary across states. -/
theorem policy_loss_le (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (π : S → A) (J v : S → ℝ) (P : S → ConstrainedProgram A R Empty)
    (p : S → R → ℝ) (L U : ℝ)
    (feasible : ∀ s, π s ∈ M.menu s) (eval : policyStep M β π J = J)
    (budget : ∀ s, ∀ a ∈ M.menu s, a ∈ (P s).feasible)
    (objective : ∀ s, ∀ a ∈ M.menu s, (P s).objective a = score M β v s a)
    (hp : ∀ s r, 0 ≤ p s r)
    (upper : ∀ s a, (P s).lagrangian (p s) 0 a ≤ v s + U)
    (lower : ∀ s, v s + L ≤ (P s).objective (π s)) (x : S) :
    valueFunction M β hβ x - J x ≤ (U - L) / (1 - (β : ℝ)) := by
  let V := valueFunction M β hβ
  have hu : V x - v x ≤ U / (1 - (β : ℝ)) := by
    apply comparison M β hβ
    intro s
    obtain ⟨a, ha, he⟩ := attained M β V s
    refine ⟨a, ?_⟩
    have hv : V s = score M β V s a := (congrFun (fixed M β hβ) s).symm.trans he
    have hs := ((P s).objective_le_lagrangian 0 (hp s) (budget s a ha)).trans (upper s a)
    rw [objective s a ha] at hs
    unfold score at hs hv
    linarith
  have hl : v x - J x ≤ -L / (1 - (β : ℝ)) := by
    apply comparison M β hβ
    intro s
    refine ⟨π s, ?_⟩
    have he : score M β J s (π s) = J s := congrFun eval s
    have hs := lower s
    rw [objective s _ (feasible s)] at hs
    unfold score at he hs
    linarith
  rw [show (U - L) / (1 - (β : ℝ)) = U / (1 - (β : ℝ)) + -L / (1 - (β : ℝ)) by ring]
  change V x - J x ≤ _
  linarith

/-- Simultaneous resource budgets for indivisible projects. Gains include continuation. -/
def portfolio (base : ℝ) (gain : I → ℝ) (use : R → I → ℝ) (cap : R → ℝ) :
    ConstrainedProgram (Finset I) R Empty where
  objective B := base + ∑ i ∈ B, gain i
  ineq r B := cap r - ∑ i ∈ B, use r i
  eq _ _ := 0

variable (base : ℝ) (gain : I → ℝ) (use : R → I → ℝ) (cap p : R → ℝ)

/-- Project gain after charging for each resource. -/
def net (i : I) := gain i - ∑ r, p r * use r i

theorem priced_eq (B : Finset I) :
    (portfolio base gain use cap).lagrangian p 0 B =
      base + ∑ r, p r * cap r + ∑ i ∈ B, net gain use p i := by
  simp only [ConstrainedProgram.lagrangian, portfolio, mul_zero, Finset.sum_const_zero,
    add_zero, net,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := B)]
  ring

variable [Fintype I]

/-- The priced upper envelope, computable without listing feasible portfolios. -/
def envelope := base + ∑ r, p r * cap r + ∑ i, max (net gain use p i) 0

theorem priced_le (B : Finset I) :
    (portfolio base gain use cap).lagrangian p 0 B ≤ envelope base gain use cap p := by
  rw [priced_eq, envelope]
  apply add_le_add_right
  exact (Finset.sum_le_sum (fun i _ ↦ le_max_left (net gain use p i) 0)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ ↦ le_max_right _ _))

/-- Selecting every positive net gain attains the priced envelope. This selection can
violate hard budgets and is only used to evaluate the upper bound. -/
theorem priced_attained :
    (portfolio base gain use cap).lagrangian p 0
      (Finset.univ.filter fun i ↦ 0 < net gain use p i) = envelope base gain use cap p := by
  rw [priced_eq, envelope, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact (max_eq_left (le_of_lt ‹_›)).symm
  · exact (max_eq_right (le_of_not_gt ‹_›)).symm

/-- Apply the dynamic bound without enumerating bundles in the upper residual test.
Only feasible actions need to agree with the additive score representation. -/
theorem portfolio_loss_le (M : Model S (Finset I)) (β : ℝ≥0) (hβ : β < 1)
    (π : S → Finset I) (J v b : S → ℝ) (w : S → I → ℝ) (a : S → R → I → ℝ)
    (capacity price : S → R → ℝ) (L U : ℝ)
    (feasible : ∀ s, π s ∈ M.menu s) (eval : policyStep M β π J = J)
    (budget : ∀ s, ∀ B ∈ M.menu s, ∀ r, ∑ i ∈ B, a s r i ≤ capacity s r)
    (repr : ∀ s, ∀ B ∈ M.menu s, score M β v s B = b s + ∑ i ∈ B, w s i)
    (hp : ∀ s r, 0 ≤ price s r)
    (upper : ∀ s, envelope (b s) (w s) (a s) (capacity s) (price s) ≤ v s + U)
    (lower : ∀ s, v s + L ≤ b s + ∑ i ∈ π s, w s i) (x : S) :
    valueFunction M β hβ x - J x ≤ (U - L) / (1 - (β : ℝ)) := by
  refine policy_loss_le M β hβ π J v (fun s ↦ portfolio (b s) (w s) (a s) (capacity s))
    price L U feasible eval ?_ (fun s B hB ↦ (repr s B hB).symm) hp ?_ lower x
  · exact fun s B hB ↦ ⟨fun r ↦ sub_nonneg.mpr (budget s B hB r), fun j ↦ nomatch j⟩
  · exact fun s B ↦ (priced_le _ _ _ _ _ B).trans (upper s)

/-- Three crews and three projects. Each project needs both crews other than its namesake. -/
def crew (r i : Fin 3) : ℝ := if i ≠ r then 1 else 0

/-- Each crew has one available shift and each completed project pays one. -/
def triangle := portfolio 0 (fun _ ↦ 1) crew (fun _ ↦ 1)

theorem triangle_optimal : ({0} : Finset (Fin 3)) ∈ triangle.solutions := by
  have count (B : Finset (Fin 3)) (r : Fin 3) :
      triangle.ineq r B = 1 - ((B.erase r).card : ℝ) := by
    have hf : B.filter (fun i ↦ i ≠ r) = B.erase r := by ext; simp [and_comm]
    simp only [triangle, portfolio, crew, ← Finset.sum_filter, hf, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have bound : ∀ B : Finset (Fin 3), (∀ r, (B.erase r).card ≤ 1) → B.card ≤ 1 := by
    decide
  rw [ConstrainedProgram.mem_solutions_iff]
  constructor
  · refine ⟨fun r ↦ ?_, fun j ↦ nomatch j⟩
    rw [count, sub_nonneg]
    exact_mod_cast (show (({0} : Finset (Fin 3)).erase r).card ≤ 1 from
      (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))
  · intro B hB
    have hb := bound B fun r ↦ by
      have h := hB.1 r
      rw [count, sub_nonneg] at h
      exact_mod_cast h
    simpa [triangle, portfolio] using (show (B.card : ℝ) ≤ 1 by exact_mod_cast hb)

/-- Every price vector leaves at least half a unit of certificate gap, even though
the singleton is optimal. Charging half per crew attains the least upper bound. -/
theorem triangle_gap (q : Fin 3 → ℝ) :
    triangle.objective {0} + 1 / 2 ≤ envelope 0 (fun _ ↦ 1) crew (fun _ ↦ 1) q ∧
    envelope 0 (fun _ ↦ 1) crew (fun _ ↦ 1) (fun _ ↦ 1 / 2) = triangle.objective {0} + 1 / 2 := by
  constructor
  · have bound (x y z : ℝ) :
        3 / 2 ≤ x + y + z + (max (1 - (y + z)) 0 + max (1 - (x + z)) 0 +
          max (1 - (x + y)) 0) := by
      linarith only [le_max_left (1 - (y + z)) 0, le_max_right (1 - (y + z)) 0,
        le_max_left (1 - (x + z)) 0, le_max_right (1 - (x + z)) 0,
        le_max_left (1 - (x + y)) 0, le_max_right (1 - (x + y)) 0]
    norm_num [triangle, portfolio, envelope, net, crew, Fin.sum_univ_three]
    exact bound _ _ _
  · norm_num [triangle, portfolio, envelope, net, crew, Fin.sum_univ_three]

end MathEconLib.Examples.PreventionBudgets
