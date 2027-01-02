/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How many launches can a cleanup budget support?

A clear shell can host a launch earning b today. It then remains blocked until a
generation spends one cleanup permit and pays c instead of incurring damage d.
Cleanup takes the period. The next generation inherits a clear shell. Waiting in
a clear shell earns zero. The initial stock of permits is finite and never renewed.

We solve the discounted Bellman fixed point in the region where a launch with
permanent blockage cannot pay. A permit makes one more launch-cleanup cycle
possible, and the marginal Bellman value falls by two periods of discounting.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.DynamicProgramming.OrbitalPermits

open MathEconLib.DynamicProgramming NNReal

variable (N : ℕ) (b d c : ℝ) (β : ℝ≥0) (hβ : β < 1)

/-- True means blocked. The second coordinate is the unused permit count.
Action true launches in a clear shell and cleans in a blocked one. -/
def shell : FiniteDecisionProblem (Bool × Fin (N + 1)) Bool where
  feasible s := if s.1 = true ∧ s.2 = 0 then {false} else {false, true}
  feasible_nonempty s := by split <;> simp
  reward s a := if s.1 then (if a then -c else -d) else (if a then b else 0)
  transition s a := if a then
    if s.1 then (false, ⟨s.2.val - 1, by omega⟩) else (true, s.2)
    else s

/-- Discounted welfare from each inherited state. -/
def V := (shell N b d c).valueFunction β hβ

private theorem stop {x y r : ℝ} (hr' : r < 1)
    (he : x = max (r * x) y) : x = max 0 y := by
  have hx : r * x ≤ x := (le_max_left _ _).trans he.ge
  have h0 : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1-r)*x) (by linarith)
  rcases le_total (r * x) y with h | h
  · rw [max_eq_right h] at he
    exact he.trans (max_eq_right (he ▸ h0)).symm
  · rw [max_eq_left h] at he
    have hz := (mul_eq_zero.mp (show (1-r)*x = 0 by linarith)).resolve_left
      (sub_pos.mpr hr').ne'
    rw [hz, max_eq_left (by nlinarith : y ≤ 0)]

private theorem choices (s : Bool × Fin (N + 1)) (hs : ¬ (s.1 = true ∧ s.2 = 0)) :
    V N b d c β hβ s =
      max ((shell N b d c).objective β (V N b d c β hβ) s false)
        ((shell N b d c).objective β (V N b d c β hβ) s true) := by
  have hf := congrFun ((shell N b d c).bellman_valueFunction β hβ) s
  refine hf.symm.trans (le_antisymm ?_ (max_le ?_ ?_))
  · obtain ⟨a, _, ha⟩ := (shell N b d c).exists_bellman_eq β (V N b d c β hβ) s
    unfold V at *
    rw [ha]
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact (shell N b d c).objective_le_bellman β _ s (by simp [shell, hs])
  · exact (shell N b d c).objective_le_bellman β _ s (by simp [shell, hs])

/-- In a clear shell waiting forever is worth zero. -/
theorem clear (i : Fin (N + 1)) :
    V N b d c β hβ (false, i) = max 0 (b + (β : ℝ) * V N b d c β hβ (true, i)) := by
  apply stop (NNReal.coe_lt_one.mpr hβ)
  simpa [FiniteDecisionProblem.objective, shell] using
    choices N b d c β hβ (false, i) (by simp)

/-- Without a permit, inherited blockage lasts forever. -/
theorem blocked_zero :
    V N b d c β hβ (true, 0) = -d / (1 - (β : ℝ)) := by
  let s : Bool × Fin (N + 1) := (true, 0)
  have hf := congrFun ((shell N b d c).bellman_valueFunction β hβ) s
  obtain ⟨a, ha, he⟩ := (shell N b d c).exists_bellman_eq β (V N b d c β hβ) s
  have : a = false := by simpa [shell, s] using ha
  subst a
  have h : V N b d c β hβ s = -d + (β : ℝ) * V N b d c β hβ s := hf.symm.trans he
  apply (eq_div_iff (sub_pos.mpr (NNReal.coe_lt_one.mpr hβ)).ne').2
  dsimp [s] at h
  linarith

/-- If cleanup costs at most perpetual damage, immediate cleanup attains the value. -/
theorem blocked (i : Fin (N + 1)) (hi : i ≠ 0)
    (hc : (1 - (β : ℝ)) * c ≤ d) :
    V N b d c β hβ (true, i) =
      -c + (β : ℝ) * V N b d c β hβ (false, ⟨i.val - 1, by omega⟩) := by
  let j : Fin (N + 1) := ⟨i.val - 1, by omega⟩
  have hn : 0 ≤ V N b d c β hβ (false, j) := by
    rw [clear]
    exact le_max_left _ _
  have he : V N b d c β hβ (true, i) =
      max (-d + (β : ℝ) * V N b d c β hβ (true, i))
        (-c + (β : ℝ) * V N b d c β hβ (false, j)) :=
    choices N b d c β hβ (true, i) (by simp [hi])
  have hw := (le_max_right _ _).trans he.ge
  change V N b d c β hβ (true, i) = -c + (β : ℝ) * V N b d c β hβ (false, j)
  refine le_antisymm ?_ hw
  by_contra! h
  have hh := (sub_pos.mpr (NNReal.coe_lt_one.mpr hβ))
  have hn' := mul_nonneg hh.le (mul_nonneg β.coe_nonneg hn)
  have ht := mul_lt_mul_of_pos_left h hh
  have hm := he.le
  rw [le_max_iff] at hm
  rcases hm with hm | hm <;> linarith

/-- When a permanently blocking launch cannot pay, the value of a clear shell
is the sum of discounted positive cycle surpluses, one per remaining permit. -/
theorem clear_value (hb : b ≤ (β : ℝ) * (d / (1 - (β : ℝ))))
    (hc : (1 - (β : ℝ)) * c ≤ d) (i : Fin (N + 1)) :
    V N b d c β hβ (false, i) =
      (∑ t ∈ Finset.range i.val, ((β : ℝ) ^ 2) ^ t) * max 0 (b - (β : ℝ) * c) := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    rw [clear]
    change max 0 (b + (β : ℝ) * V N b d c β hβ (true, 0)) = _
    rw [blocked_zero, neg_div, mul_neg, max_eq_left (by linarith)]
    simp
  | succ n ih =>
    have hn' : n < N + 1 := by omega
    rw [clear, blocked N b d c β hβ _ (by simp) hc]
    change max 0 (b + (β : ℝ) * (-c + (β : ℝ) * V N b d c β hβ (false, ⟨n, hn'⟩))) =
      (∑ t ∈ Finset.range (n + 1), ((β : ℝ) ^ 2) ^ t) * _
    rw [ih hn', Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ ((β : ℝ) ^ 2)]
    rw [← Finset.sum_mul]
    rcases le_total 0 (b - (β : ℝ) * c) with h | h
    · rw [max_eq_right h]
      have hs := Finset.sum_nonneg (s := Finset.range n)
        (fun t _ ↦ pow_nonneg (sq_nonneg (β : ℝ)) t)
      have hm := mul_nonneg (sq_nonneg (β : ℝ)) (mul_nonneg hs h)
      rw [max_eq_right (by linarith only [h, hm])]
      ring
    · rw [max_eq_left h, mul_zero, mul_zero, mul_zero, add_zero, mul_neg]
      exact max_eq_left (by linarith)

/-- The next permit's marginal value falls by two discount periods per prior cycle. -/
theorem extra_permit (hb : b ≤ (β : ℝ) * (d / (1 - (β : ℝ))))
    (hc : (1 - (β : ℝ)) * c ≤ d) (i : Fin N) :
    V N b d c β hβ (false, i.succ) - V N b d c β hβ (false, i.castSucc) =
      ((β : ℝ) ^ 2) ^ i.val * max 0 (b - (β : ℝ) * c) := by
  rw [clear_value N b d c β hβ hb hc, clear_value N b d c β hβ hb hc,
    Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
  ring

/-- With launch benefit three, damage four, cleanup cost two and half discount,
the first permit adds two and the second adds one half. -/
theorem two_permits :
    V 2 3 4 2 (1 / 2) (by norm_num) (false, 2) = 5 / 2 := by
  rw [clear_value _ _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

end MathEconLibExamples.DynamicProgramming.OrbitalPermits
