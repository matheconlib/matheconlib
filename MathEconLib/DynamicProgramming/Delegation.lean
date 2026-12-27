/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith

/-!
# The value of a recurring delegation option

A principal retains the incumbent menu and can instead refer the current task to a
reviewer for a fee. Referral can change the law of tomorrow's state. The option
is available again tomorrow, irrespective of today's choice.

* `value_eq_iff` tests whether access leaves the whole value function unchanged,
  using only the incumbent value. A tie can change the choice set.
* `gain_le_lift` certifies strict improvement at any state with a profitable referral
  followed by the incumbent policy. Other states may benefit through future visits.
* `lift_le` bounds that propagation by capitalizing a uniform one-step gain bound.

This is an application of discounted dynamic programming as in Richard Bellman
(1957), *Dynamic Programming*, Princeton University Press.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.Delegation

open StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)
  (u fee : S → ℝ) (Q : S → FinDist S)

/-- The extra action `none` pays the reviewer's gross return less the per-use fee.
All existing actions retain their payoffs and transition laws. -/
def extend : Model S (Option A) where
  menu s := by
    classical
    exact insert none ((M.menu s).image some)
  available _ := by
    classical
    exact ⟨none, Finset.mem_insert_self _ _⟩
  reward s a := a.elim (u s - fee s) (M.reward s)
  row s a := a.elim (Q s) (M.row s)

/-- The expanded update is the better of continuing in-house and delegating once,
with the same continuation table for both choices. -/
theorem bellman_extend (v : S → ℝ) (s : S) :
    bellman (extend M u fee Q) β v s =
      max (bellman M β v s) (u s - fee s + (β : ℝ) * (Q s).expect v) := by
  classical
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := attained (extend M u fee Q) β v s
    rw [he]
    cases a with
    | none => exact le_max_right _ _
    | some a =>
      have h : a ∈ M.menu s := by simpa [extend] using ha
      exact (score_le_bellman M β v s h).trans (le_max_left _ _)
  · apply max_le
    · obtain ⟨a, ha, he⟩ := attained M β v s
      rw [he]
      exact score_le_bellman (extend M u fee Q) β v s (a := some a) (by simp [extend, ha])
    · exact score_le_bellman (extend M u fee Q) β v s (a := none) (by simp [extend])

private theorem compare_tables (hβ : β < 1) (v w : S → ℝ) (D : ℝ)
    (hv : ∀ s, v s ≤ bellman M β v s) (hw : ∀ s, bellman M β w s ≤ w s + D) (s : S) :
    v s - w s ≤ D / (1 - (β : ℝ)) := by
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j - w j)
    ⟨s, Finset.mem_univ _⟩
  refine (hm s (Finset.mem_univ _)).trans ?_
  obtain ⟨a, ha, he⟩ := attained M β v i
  have h := (M.row i a).expect_mono (fun j ↦ v j - w j) (fun _ ↦ v i - w i)
    (fun j ↦ hm j (Finset.mem_univ _))
  rw [FinDist.expect_sub, FinDist.expect_const] at h
  have h₁ := (hv i).trans he.le
  have h₂ := (score_le_bellman M β w i ha).trans (hw i)
  unfold score at h₁ h₂
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h β.coe_nonneg]

variable (hβ : β < 1)

/-- Retaining all original actions guarantees weak improvement everywhere. -/
theorem value_le :
    valueFunction M β hβ ≤ valueFunction (extend M u fee Q) β hβ := by
  intro s
  have h := compare_tables (extend M u fee Q) β hβ (valueFunction M β hβ)
    (valueFunction (extend M u fee Q) β hβ) 0
    (fun i ↦ by rw [bellman_extend, fixed]; exact le_max_left _ _)
    (fun i ↦ by rw [fixed, add_zero]) s
  rwa [zero_div, sub_nonpos] at h

/-- Delegating once and returning to the incumbent policy gives a lower bound on the lift. -/
theorem gain_le_lift (s : S) :
    u s + (β : ℝ) * (Q s).expect (valueFunction M β hβ) - valueFunction M β hβ s - fee s ≤
      valueFunction (extend M u fee Q) β hβ s - valueFunction M β hβ s := by
  have h := congrFun (fixed (extend M u fee Q) β hβ) s
  rw [bellman_extend] at h
  have hm := (Q s).expect_mono _ _ (value_le M β u fee Q hβ)
  linarith only [(le_max_right _ _).trans h.le, mul_le_mul_of_nonneg_left hm β.coe_nonneg]

/-- A bound on the net gain from a single delegation controls the value of repeated use. -/
theorem lift_le {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, u i + (β : ℝ) * (Q i).expect (valueFunction M β hβ) -
      valueFunction M β hβ i - fee i ≤ D) (s : S) :
    valueFunction (extend M u fee Q) β hβ s - valueFunction M β hβ s ≤ D / (1 - (β : ℝ)) := by
  apply compare_tables (extend M u fee Q) β hβ
  · intro i
    rw [fixed]
  · intro i
    rw [bellman_extend, fixed]
    exact max_le (le_add_of_nonneg_right hD) (by linarith only [h i])

/-- Exact fee test for unchanged value everywhere, expressed at the incumbent table. -/
theorem value_eq_iff :
    valueFunction (extend M u fee Q) β hβ = valueFunction M β hβ ↔
      ∀ i, u i + (β : ℝ) * (Q i).expect (valueFunction M β hβ) -
        valueFunction M β hβ i ≤ fee i := by
  constructor
  · intro he i
    have h := gain_le_lift M β u fee Q hβ i
    rwa [he, sub_self, sub_nonpos] at h
  · intro h
    apply le_antisymm _ (value_le M β u fee Q hβ)
    intro i
    have hi := lift_le M β u fee Q hβ le_rfl (fun j ↦ sub_nonpos.mpr (h j)) i
    rwa [zero_div, sub_nonpos] at hi

end MathEconLib.DynamicProgramming.Delegation
