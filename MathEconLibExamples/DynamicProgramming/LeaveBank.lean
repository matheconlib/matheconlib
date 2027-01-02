/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saving a leave day for a future disruption

A worker holds a bank of paid leave days. Each period a disruption with loss `X i` is drawn
from a fixed finite law `d`; the worker sees the loss and then either spends a day, avoiding
the loss, or saves it. Unused days expire at the horizon. `leaveValue d X β n k` is the
expected discounted loss avoided with `n` periods and `k` days left.

## Main results

* `use_day_iff`: spending a day is weakly optimal exactly when the observed loss is at least
  the discounted marginal value of the day.
* `marginal_antitone`: the marginal value of a day is weakly decreasing in the bank size
  (diminishing returns), via the sandwich `marginal_bounds`.
* `marginal_zero`, `marginal_nonneg`: a day beyond the horizon is worthless, and an extra day
  never hurts, even with signed losses.
* `expect_iterate_bellman`: `leaveValue` is the expectation of `n` rounds of value iteration
  for the finite model `model d X K` of `MathEconLib.DynamicProgramming.StochasticBellman`,
  so `spend_iff` states the threshold rule for that model's Bellman scores.

The structure is the single-resource capacity-control problem of revenue management, where
the analogous monotonicity of the marginal value of capacity yields critical-value booking
policies (Lee and Hersh 1993). Here the decision is binary, the loss law does not depend on
time, and only short-term income replacement is modelled; the labour-market effects surveyed
by Rossin-Slater (2017) are not formalized.

## References

Tak C. Lee and Marvin Hersh (1993), *A Model for Dynamic Airline Seat Inventory Control with
Multiple Seat Bookings*, *Transportation Science* **27**(3), 252–265.
[DOI: 10.1287/trsc.27.3.252](https://doi.org/10.1287/trsc.27.3.252).

Maya Rossin-Slater (2017), *Maternity and Family Leave Policy*, NBER Working Paper 23069.
[DOI: 10.3386/w23069](https://doi.org/10.3386/w23069).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.DynamicProgramming.LeaveBank

variable {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ) (β : ℝ)

/-- Expected discounted losses avoided with n periods and k days remaining. -/
def leaveValue : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => d.expect fun i ↦
      max (X i + β * leaveValue n k) (β * leaveValue n (k + 1))

/-- Increment from adding one day to a bank of k days. -/
def marginal (n k : ℕ) : ℝ :=
  leaveValue d X β n (k + 1) - leaveValue d X β n k

/-- Spending a day is weakly optimal exactly at and above its continuation cost. -/
theorem use_day_iff (n k : ℕ) (x : ℝ) :
    β * leaveValue d X β n (k + 1) ≤ x + β * leaveValue d X β n k ↔
      β * marginal d X β n k ≤ x := by
  unfold marginal
  constructor <;> intro h <;> linarith

private theorem sandwich (x a b c : ℝ) (h : c - b ≤ b - a) :
    c - b ≤ max (x + b) c - max (x + a) b ∧
    max (x + b) c - max (x + a) b ≤ b - a := by
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith [le_max_left (x + b) c])
      (by linarith [le_max_right (x + b) c])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (x + a) b])
      (by linarith [le_max_right (x + a) b])

/-- The new increment lies between adjacent discounted increments of the shorter horizon. -/
theorem marginal_bounds (hb : 0 ≤ β) (n k : ℕ)
    (h : marginal d X β n (k + 1) ≤ marginal d X β n k) :
    β * marginal d X β n (k + 1) ≤ marginal d X β (n + 1) (k + 1) ∧
    marginal d X β (n + 1) (k + 1) ≤ β * marginal d X β n k := by
  have ht := mul_le_mul_of_nonneg_left h hb
  unfold marginal at ht ⊢
  rw [leaveValue, leaveValue, ← d.expect_sub]
  simp only [mul_sub] at ht ⊢
  constructor
  · rw [← d.expect_const (β * leaveValue d X β n (k + 1 + 1) -
      β * leaveValue d X β n (k + 1))]
    exact d.expect_mono _ _ fun i ↦ (sandwich (X i) _ _ _ ht).1
  · rw [← d.expect_const (β * leaveValue d X β n (k + 1) - β * leaveValue d X β n k)]
    exact d.expect_mono _ _ fun i ↦ (sandwich (X i) _ _ _ ht).2

private theorem first (n : ℕ) :
    β * marginal d X β n 0 ≤ marginal d X β (n + 1) 0 := by
  have hz : leaveValue d X β n 0 = 0 := by cases n <;> simp [leaveValue]
  unfold marginal
  rw [hz, sub_zero, leaveValue, leaveValue, sub_zero]
  exact (d.expect_const (β * leaveValue d X β n 1)).ge.trans
    (d.expect_mono _ _ fun i ↦ le_max_right _ _)

/-- More remaining leave weakly reduces the value of another day. -/
theorem marginal_antitone (hb : 0 ≤ β) (n : ℕ) : Antitone (marginal d X β n) := by
  induction n with
  | zero =>
    intro i j _
    simp [marginal, leaveValue]
  | succ n ih =>
    apply antitone_nat_of_succ_le
    intro k
    have hi := (marginal_bounds d X β hb n k (ih (Nat.le_succ k))).2
    apply hi.trans
    cases k with
    | zero => exact first d X β n
    | succ j => exact (marginal_bounds d X β hb n j (ih (Nat.le_succ j))).1

/-- Beyond the horizon, an extra day expires unused. -/
theorem marginal_zero (n k : ℕ) (h : n ≤ k) : marginal d X β n k = 0 := by
  induction n generalizing k with
  | zero => simp [marginal, leaveValue]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have ha := sub_eq_zero.mp (show leaveValue d X β n (k + 1) -
        leaveValue d X β n k = 0 from ih k (by omega))
      have hb := sub_eq_zero.mp (show leaveValue d X β n (k + 2) -
        leaveValue d X β n (k + 1) = 0 from ih (k + 1) (by omega))
      unfold marginal
      rw [leaveValue, leaveValue, hb, ha, sub_self]

/-- Additional leave never reduces value, even if some observed payoffs are negative. -/
theorem marginal_nonneg (hb : 0 ≤ β) (n k : ℕ) : 0 ≤ marginal d X β n k := by
  have h := marginal_antitone d X β hb n (Nat.le_add_right k n)
  rw [marginal_zero d X β n (k + n) (by omega)] at h
  exact h

private theorem leaveValue_zero_days (n : ℕ) : leaveValue d X β n 0 = 0 := by
  cases n <;> simp [leaveValue]

/-! ### The leave problem as a finite Markov decision model -/

section Bellman

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

variable [DecidableEq α] (K : ℕ)

/-- Days left after a decision: spending removes one day, saving keeps the bank. -/
def daysAfter (k : Fin (K + 1)) (use : Bool) : Fin (K + 1) :=
  if use then ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ else k

/-- The leave problem with at most `K` banked days. A state records the days left and the
current loss; spending (`true`) is feasible only with a positive bank. -/
def model : Model (Fin (K + 1) × α) Bool where
  menu s := if s.1.val = 0 then {false} else Finset.univ
  available s := by
    show (if s.1.val = 0 then ({false} : Finset Bool) else Finset.univ).Nonempty
    split_ifs <;> simp
  reward s use := if use then X s.2 else 0
  row s use := d.map fun j ↦ (daysAfter K s.1 use, j)

/-- A Bellman score depends on the continuation only through its expectation per bank size. -/
theorem score_of_expect (δ : ℝ≥0) (v : Fin (K + 1) × α → ℝ) (L : ℕ → ℝ)
    (hv : ∀ k, d.expect (fun i ↦ v (k, i)) = L k) (s : Fin (K + 1) × α) (a : Bool) :
    score (model d X K) δ v s a = (if a then X s.2 else 0) + δ * L (daysAfter K s.1 a) := by
  rw [score]
  change (if a then X s.2 else 0) +
    (δ : ℝ) * (d.map fun j ↦ (daysAfter K s.1 a, j)).expect v = _
  simp only [FinDist.expect_map, Function.comp_def, hv]

/-- `leaveValue` is the expected value of `n` rounds of value iteration from zero. -/
theorem expect_iterate_bellman (δ : ℝ≥0) (n : ℕ) (k : Fin (K + 1)) :
    d.expect (fun i ↦ (bellman (model d X K) δ)^[n] 0 (k, i)) = leaveValue d X δ n k := by
  induction n generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply, leaveValue]
    exact d.expect_const 0
  | succ n ih =>
    have hs := score_of_expect d X K δ _ (leaveValue d X δ n) ih
    rcases k with ⟨_ | m, hm⟩
    · have hk : ∀ i, (bellman (model d X K) δ)^[n + 1] 0 (⟨0, hm⟩, i) = 0 := by
        intro i
        rw [Function.iterate_succ_apply']
        obtain ⟨a, ha, he⟩ :=
          attained (model d X K) δ ((bellman (model d X K) δ)^[n] 0) (⟨0, hm⟩, i)
        have hf : a = false := by simpa [model] using ha
        subst hf
        rw [he, hs]
        simp [daysAfter, leaveValue_zero_days]
      change d.expect _ = leaveValue d X δ (n + 1) 0
      rw [leaveValue_zero_days]
      simp only [hk]
      exact d.expect_const 0
    · have hk : ∀ i, (bellman (model d X K) δ)^[n + 1] 0 (⟨m + 1, hm⟩, i) =
          max (X i + δ * leaveValue d X δ n m) (δ * leaveValue d X δ n (m + 1)) := by
        intro i
        rw [Function.iterate_succ_apply']
        have h1 := hs (⟨m + 1, hm⟩, i) true
        have h2 := hs (⟨m + 1, hm⟩, i) false
        simp only [daysAfter, Bool.false_eq_true, ↓reduceIte, zero_add,
          add_tsub_cancel_right] at h1 h2
        have hmem : ∀ a, a ∈ (model d X K).menu (⟨m + 1, hm⟩, i) := fun a ↦ by
          simp [model]
        apply le_antisymm
        · obtain ⟨a, -, ha⟩ :=
            attained (model d X K) δ ((bellman (model d X K) δ)^[n] 0) (⟨m + 1, hm⟩, i)
          rw [ha]
          cases a
          · rw [h2]; exact le_max_right _ _
          · rw [h1]; exact le_max_left _ _
        · refine max_le ?_ ?_
          · rw [← h1]; exact score_le_bellman _ _ _ _ (hmem true)
          · rw [← h2]; exact score_le_bellman _ _ _ _ (hmem false)
      change d.expect _ = leaveValue d X δ (n + 1) (m + 1)
      rw [leaveValue]
      exact congrArg d.expect (funext hk)

/-- The threshold rule for the model's Bellman scores: with `n` periods left after today and
`m + 1` days in the bank, spending scores at least as well as saving exactly when the
observed loss reaches the discounted marginal value of the `(m + 1)`-st day. -/
theorem spend_iff (δ : ℝ≥0) (n m : ℕ) (hm : m + 1 < K + 1) (i : α) :
    score (model d X K) δ ((bellman (model d X K) δ)^[n] 0) (⟨m + 1, hm⟩, i) false ≤
        score (model d X K) δ ((bellman (model d X K) δ)^[n] 0) (⟨m + 1, hm⟩, i) true ↔
      δ * marginal d X δ n m ≤ X i := by
  have hs := score_of_expect d X K δ _ (leaveValue d X δ n) (expect_iterate_bellman d X K δ n)
  rw [hs, hs]
  simp only [daysAfter, Bool.false_eq_true, ↓reduceIte, zero_add, add_tsub_cancel_right]
  exact use_day_iff d X δ n m (X i)

end Bellman

end MathEconLibExamples.DynamicProgramming.LeaveBank
