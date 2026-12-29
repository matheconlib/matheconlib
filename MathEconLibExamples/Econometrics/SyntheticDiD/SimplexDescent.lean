/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Segment search and convergence at a checkable tolerance

An accelerated iterate is allowed whenever it does at least as well as the
ordinary conditional-gradient line search. The loss error has a last-iterate
bound. The computable gap has a separate bound at some iterate in a block.
See Jaggi (2013), https://proceedings.mlr.press/v28/jaggi13.html.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Descent

/-- Exact minimizer on [0,1] of D s² − G s. Use a full step at zero curvature. -/
noncomputable def step (G D : ℝ) (hG : 0 ≤ G) : unitInterval := by
  by_cases h : 2 * D ≤ G
  · exact 1
  · have hp : 0 < 2 * D := hG.trans_lt (lt_of_not_ge h)
    exact ⟨G / (2 * D), div_nonneg hG hp.le, (div_le_one hp).mpr (le_of_not_ge h)⟩

/-- A feasible exact line search dominates every trial step. -/
theorem step_min (G D : ℝ) (hG : 0 ≤ G) (hD : 0 ≤ D) (s : unitInterval) :
    D * (step G D hG : ℝ)^2 - G * (step G D hG : ℝ) ≤ D * (s : ℝ)^2 - G * (s : ℝ) := by
  unfold step
  split
  next h =>
    change D * (1 : ℝ)^2 - G * 1 ≤ _
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s.property.2)
    nlinarith [mul_nonneg hD (sq_nonneg (1 - (s : ℝ)))]
  next h =>
    have hp : 0 < D := by linarith
    change D * (G / (2 * D))^2 - G * (G / (2 * D)) ≤ _
    field_simp
    nlinarith [sq_nonneg (2 * D * (s : ℝ) - G)]

/-- Objective error h and an observable gap G along a sequence of iterates. -/
structure Trace (h G : ℕ → ℝ) (R : ℝ) : Prop where
  radius : 0 ≤ R
  nonneg : ∀ n, 0 ≤ h n
  bound : ∀ n, h n ≤ G n
  decrease : ∀ n (s : unitInterval),
    h (n + 1) ≤ h n - (s : ℝ) * G n + (s : ℝ)^2 * R

variable {h G : ℕ → ℝ} {R : ℝ}

private noncomputable def trial (n : ℕ) : unitInterval :=
  ⟨2 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

theorem Trace.antitone (H : Trace h G R) : Antitone h := by
  apply antitone_nat_of_succ_le
  intro n
  simpa using H.decrease n 0

/-- After n ≥ 1 updates, excess loss is at most 4R/(n+2), regardless of the start. -/
theorem Trace.last (H : Trace h G R) (n : ℕ) (hn : 1 ≤ n) :
    h n ≤ 4 * R / ((n : ℝ) + 2) := by
  have hR := H.radius
  induction n, hn using Nat.le_induction with
  | base =>
    have hb := H.decrease 0 1
    norm_num at hb ⊢
    linarith [H.bound 0]
  | succ n _ ih =>
    have hb := H.decrease n (trial n)
    have ht := mul_le_mul_of_nonneg_left (H.bound n) (trial n).property.1
    have hu := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (trial n).property.2)
    calc
      _ ≤ (1 - (trial n : ℝ)) * (4 * R / ((n : ℝ) + 2)) +
          (trial n : ℝ)^2 * R := by linarith
      _ ≤ _ := by
        simp only [trial, Nat.cast_succ]
        field_simp
        nlinarith

/-- At least one of the next N full gap checks passes 4R/N. This is a
stopping guarantee for a quantity available without knowing the optimum. -/
theorem Trace.gap_in_block (H : Trace h G R) (N : ℕ) (hN : 1 ≤ N) :
    ∃ j < N, G (N + j) ≤ 4 * R / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hR := H.radius
  by_contra! hbad
  let a := (trial N : ℝ) * (4 * R / (N : ℝ)) - (trial N : ℝ)^2 * R
  have hstep (j : ℕ) (hj : j < N) : h (N + (j + 1)) < h (N + j) - a := by
    have ht : 0 < (trial N : ℝ) := by simp only [trial]; positivity
    have hh := mul_lt_mul_of_pos_left (hbad j hj) ht
    rw [← Nat.add_assoc]
    dsimp only [a]
    linarith [H.decrease (N + j) (trial N)]
  have hsum (j : ℕ) (hj : j ≤ N) : h (N + j) ≤ h N - (j : ℝ) * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega), hstep j hj]
  have hlast : h (N + N) < h N - (N : ℝ) * a := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    have hb := hstep j (by omega)
    have hc := hsum j (by omega)
    rw [show j + 1 = N from hj.symm] at hb
    have hcast : (N : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj
    rw [hcast]
    linarith
  have ha : 4 * R / ((N : ℝ) + 2) ≤ (N : ℝ) * a := by
    simp only [a, trial]
    field_simp
    nlinarith
  linarith [H.nonneg (N + N), H.last N hN]

end MathEconLib.Examples.Econometrics.SyntheticDiD.Descent
