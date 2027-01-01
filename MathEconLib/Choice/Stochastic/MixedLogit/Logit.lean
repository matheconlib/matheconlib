/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Individual relative-attraction shares

Positive alternative-specific factors normalize relative attractions into choice probabilities.
The resulting share map is continuous on the closed simplex and preserves its faces. Its strict
substitution property follows by comparing the total unnormalized weight of a rising set with
that of its complement; no coordinate needs to be strictly positive.
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Choice.Stochastic.MixedLogit

variable {J : Type*} [Fintype J]

/-- Individual choice shares with positive taste factors and relative attractions `x`. -/
noncomputable def logit (a x : J → ℝ) (j : J) : ℝ :=
  a j * x j / ∑ k, a k * x k

/-- The normalizing weight is strictly positive everywhere on the closed simplex. -/
theorem logit_denom_pos {a x : J → ℝ} (ha : ∀ j, 0 < a j)
    (hx : x ∈ simplex J) : 0 < ∑ j, a j * x j := by
  have hex : ∃ j, 0 < x j := by
    by_contra! h
    have hsum : ∑ j, x j ≤ 0 := Finset.sum_nonpos fun j _ ↦ h j
    linarith [hx.2]
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (ha k).le (hx.1 k))
    ⟨j, Finset.mem_univ j, mul_pos (ha j) hj⟩

/-- The individual probabilities are nonnegative, sum to one, and preserve zero coordinates. -/
theorem logit_shareSystem {a : J → ℝ} (ha : ∀ j, 0 < a j) :
    ShareSystem (logit a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun j ↦ div_nonneg (mul_nonneg (ha j).le (hx.1 j))
      (logit_denom_pos ha hx).le, ?_⟩
    simp only [logit, ← Finset.sum_div]
    exact div_self (logit_denom_pos ha hx).ne'
  · apply continuousOn_pi.mpr
    intro j
    exact (continuousOn_const.mul (continuous_apply j).continuousOn).div
      (continuous_finsetSum _ (fun k _ ↦
        continuous_const.mul (continuous_apply k))).continuousOn
      (fun x hx ↦ (logit_denom_pos ha hx).ne')
  · intro x _ j hj
    simp [logit, hj]

/-- Multiplying every attraction by the same positive number leaves all shares unchanged. -/
theorem logit_scale (a x : J → ℝ) {c : ℝ} (hc : 0 < c) :
    logit a (fun j ↦ c * x j) = logit a x := by
  funext j
  simp only [logit]
  have hsum : (∑ k, a k * (c * x k)) = c * ∑ k, a k * x k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, show a j * (c * x j) = c * (a j * x j) by ring]
  exact mul_div_mul_left _ _ hc.ne'

/-- A rising set gains unnormalized weight and its complement strictly loses weight.
The strict loss follows from equality of the two attraction totals. -/
theorem logit_weight_partition [DecidableEq J] {a x y : J → ℝ} (ha : ∀ j, 0 < a j)
    (hx : x ∈ simplex J) (hy : y ∈ simplex J) (S : Finset J) (hS : S.Nonempty)
    (hin : ∀ j ∈ S, y j < x j) (hout : ∀ j ∉ S, x j ≤ y j) :
    (∑ j ∈ S, a j * y j) < (∑ j ∈ S, a j * x j) ∧
      (∑ j ∈ Sᶜ, a j * x j) < ∑ j ∈ Sᶜ, a j * y j := by
  classical
  refine ⟨Finset.sum_lt_sum_of_nonempty hS
    (fun j hj ↦ mul_lt_mul_of_pos_left (hin j hj) (ha j)), ?_⟩
  have htotal : (∑ j ∈ Sᶜ, x j) < ∑ j ∈ Sᶜ, y j := by
    have hinside := Finset.sum_lt_sum_of_nonempty hS hin
    have hpx := S.sum_add_sum_compl x
    have hpy := S.sum_add_sum_compl y
    linarith [hx.2, hy.2]
  obtain ⟨j, hj, hlt⟩ := Finset.exists_lt_of_sum_lt htotal
  exact Finset.sum_lt_sum
    (fun k hk ↦ mul_le_mul_of_nonneg_left (hout k (Finset.mem_compl.mp hk)) (ha k).le)
    ⟨j, hj, mul_lt_mul_of_pos_left hlt (ha j)⟩

/-- Individual logit has strict group substitution on the entire closed simplex. -/
theorem logit_gains {a : J → ℝ} (ha : ∀ j, 0 < a j) : Gains (logit a) := by
  classical
  intro x hx y hy S hS hin hout
  obtain ⟨hA, hB⟩ := logit_weight_partition ha hx hy S hS hin hout
  have hAy : 0 ≤ ∑ j ∈ S, a j * y j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j).le (hy.1 j)
  have hBx : 0 ≤ ∑ j ∈ Sᶜ, a j * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j).le (hx.1 j)
  have hAx : 0 < ∑ j ∈ S, a j * x j := lt_of_le_of_lt hAy hA
  have hcross : (∑ j ∈ S, a j * y j) * (∑ j ∈ Sᶜ, a j * x j) <
      (∑ j ∈ S, a j * x j) * (∑ j ∈ Sᶜ, a j * y j) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA.le hBx)
      (mul_lt_mul_of_pos_left hB hAx)
  simp only [logit, ← Finset.sum_div]
  apply (div_lt_div_iff₀ (logit_denom_pos ha hy) (logit_denom_pos ha hx)).mpr
  rw [← S.sum_add_sum_compl (fun j ↦ a j * x j),
    ← S.sum_add_sum_compl (fun j ↦ a j * y j)]
  nlinarith

end MathEconLib.Choice.Stochastic.MixedLogit
