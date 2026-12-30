/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depleting a mine under Markov uncertainty

At most one tonne can be sold each period. Unsold stock has zero terminal value.
The regime is exogenous. At positive stock, two adjacent continuation tables suffice
for a stochastic Bellman update. The forecast changes only today's knowledge about
tomorrow's regime, with no change in the continuation policy problem.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Depletion

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

variable {S : Type*} [Fintype S] (β : ℝ≥0) (P : S → FinDist S) (m : S → ℝ)

/-- Discounted value of keeping k tonnes until next period. -/
def keep (p : FinDist S) (V : ℕ → S → ℝ) (k : ℕ) : ℝ :=
  (β : ℝ) * p.expect (V k)

/-- Starting with k + 1 tonnes, wait or sell one at margin b. -/
def step (p : FinDist S) (b : ℝ) (V : ℕ → S → ℝ) (k : ℕ) : ℝ :=
  max (keep β p V (k + 1)) (b + keep β p V k)

/-- Finite-horizon value indexed by periods remaining, stock and current regime. -/
def value : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, k + 1, s => step β (P s) (m s) (value n) k

/-- A sale is optimal precisely when the margin covers the marginal continuation value. -/
theorem sell_iff (p : FinDist S) (b : ℝ) (V : ℕ → S → ℝ) (k : ℕ) :
    b + keep β p V k = step β p b V k ↔ keep β p V (k + 1) - keep β p V k ≤ b := by
  rw [step, eq_comm, max_eq_right_iff, sub_le_iff_le_add]

section Bridge

variable [DecidableEq S]

/-- Local Bellman model for a positive stock. True tags the lower inventory after a sale.
The tag records this action for the continuation lookup, not the entire stock history. -/
def model : Model (Bool × S) Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward z a := if a then m z.2 else 0
  row z a := (P z.2).map fun t ↦ (a, t)

/-- Use the two adjacent stock slices as the trial table for one Bellman update. -/
theorem value_succ (n k : ℕ) (s : S) :
    value β P m (n + 1) (k + 1) s =
      bellman (model P m) β
        (fun z ↦ value β P m n (if z.1 then k else k + 1) z.2) (false, s) := by
  let v := fun z : Bool × S ↦ value β P m n (if z.1 then k else k + 1) z.2
  have h : bellman (model P m) β v (false, s) =
      max (score (model P m) β v (false, s) false) (score (model P m) β v (false, s) true) := by
    apply le_antisymm
    · obtain ⟨a, _, ha⟩ := attained (model P m) β v (false, s)
      rw [ha]
      cases a
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (score_le_bellman _ _ _ _ (Finset.mem_univ _))
        (score_le_bellman _ _ _ _ (Finset.mem_univ _))
  rw [value, h]
  simp [step, keep, score, model, FinDist.expect_map, Function.comp_def, v]

end Bridge

/-- Each additional tonne is worth weakly less than the preceding one. -/
theorem diminishing (n k : ℕ) (s : S) :
    value β P m n (k + 2) s - value β P m n (k + 1) s ≤
      value β P m n (k + 1) s - value β P m n k s := by
  induction n generalizing k s with
  | zero => simp [value]
  | succ n ih =>
    let W := keep β (P s) (value β P m n)
    have hc (j : ℕ) : W (j + 2) - W (j + 1) ≤ W (j + 1) - W j := by
      unfold W keep
      rw [← mul_sub, ← mul_sub, ← FinDist.expect_sub, ← FinDist.expect_sub]
      exact mul_le_mul_of_nonneg_left ((P s).expect_mono _ _ (ih j)) β.coe_nonneg
    have h0 : W 0 = 0 := by
      have he : value β P m n 0 = fun _ ↦ 0 := by
        funext t
        cases n <;> simp [value]
      simp [W, keep, he, FinDist.expect_const]
    have hs (j : ℕ) : value β P m (n + 1) (j + 1) s = max (W (j + 1)) (m s + W j) := by
      rw [value]; rfl
    rw [hs (k + 1), hs k]
    have hl := le_max_left (W (k + 1)) (m s + W k)
    have hr := le_max_right (W (k + 1)) (m s + W k)
    rw [sub_le_iff_le_add]
    apply max_le
    · cases k with
      | zero => rw [value]; linarith only [hl, hc 0, h0]
      | succ j =>
        rw [hs j]
        simp only [max_def] at *
        split_ifs at * <;> linarith [hc j, hc (j + 1)]
    · cases k with
      | zero => rw [value]; linarith only [hl, hr, h0]
      | succ j =>
        rw [hs j]
        simp only [max_def] at *
        split_ifs at * <;> linarith [hc j]

/-- If selling is optimal, one more tonne in reserve cannot reverse that decision. -/
theorem sell_more (n k : ℕ) (s : S)
    (h : m s + keep β (P s) (value β P m n) k = value β P m (n + 1) (k + 1) s) :
    m s + keep β (P s) (value β P m n) (k + 1) = value β P m (n + 1) (k + 2) s := by
  rw [value, sell_iff] at h ⊢
  refine le_trans ?_ h
  unfold keep
  rw [← mul_sub, ← mul_sub, ← FinDist.expect_sub, ← FinDist.expect_sub]
  exact mul_le_mul_of_nonneg_left
    ((P s).expect_mono _ _ (diminishing β P m n k)) β.coe_nonneg

variable {Y : Type*} [Fintype Y]

private theorem pooled (d : FinDist Y) (Q : Y → FinDist S) (V : ℕ → S → ℝ) (k : ℕ) :
    keep β (d.finMixture Q) V k = d.expect (fun y ↦ keep β (Q y) V k) := by
  unfold keep
  rw [FinDist.expect_finMixture]
  exact (d.expect_smul (β : ℝ) (fun y ↦ (Q y).expect (V k))).symm

/-- Forecast value is the smaller expected regret from committing to wait or to sell.
Here d is the report law and Q gives tomorrow's regime conditional on each report.
Zero-mass reports need no special treatment. -/
theorem forecast_gain (d : FinDist Y) (Q : Y → FinDist S) (b : ℝ) (V : ℕ → S → ℝ) (k : ℕ) :
    d.expect (fun y ↦ step β (Q y) b V k) - step β (d.finMixture Q) b V k =
      min (d.expect fun y ↦ step β (Q y) b V k - keep β (Q y) V (k + 1))
        (d.expect fun y ↦ step β (Q y) b V k - (b + keep β (Q y) V k)) := by
  rw [FinDist.expect_sub, FinDist.expect_sub, FinDist.expect_const_add]
  have aux (a u v : ℝ) : a - max u v = min (a - u) (a - v) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  simp only [step, pooled, aux]

/-- One extra report can be ignored, so its option value is nonnegative. -/
theorem pooled_le (d : FinDist Y) (Q : Y → FinDist S) (b : ℝ) (V : ℕ → S → ℝ) (k : ℕ) :
    step β (d.finMixture Q) b V k ≤ d.expect (fun y ↦ step β (Q y) b V k) := by
  rw [← sub_nonneg, forecast_gain]
  exact le_min (d.expect_nonneg _ fun _ ↦ sub_nonneg.mpr (le_max_left _ _))
    (d.expect_nonneg _ fun _ ↦ sub_nonneg.mpr (le_max_right _ _))

private theorem positive_iff (d : FinDist Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    0 < d.expect f ↔ ∃ y, 0 < d.pmf y ∧ 0 < f y := by
  constructor
  · intro h
    by_contra! hn
    have he := d.expect_mono_of_support f (fun _ ↦ 0) (fun y hy ↦ hn y (Finset.mem_filter.mp hy).2)
    rw [FinDist.expect_const] at he
    exact h.not_ge he
  · rintro ⟨y, hy, hp⟩
    rw [FinDist.expect_eq_sum]
    exact Finset.sum_pos' (fun t _ ↦ smul_nonneg (d.nonneg t) (hf t))
      ⟨y, Finset.mem_univ _, smul_pos hy hp⟩

/-- A forecast is strictly valuable exactly when two positive-mass reports
strictly favor opposite actions. A tie cannot witness a strict improvement. -/
theorem forecast_strict_iff (d : FinDist Y) (Q : Y → FinDist S) (b : ℝ) (V : ℕ → S → ℝ)
    (k : ℕ) :
    step β (d.finMixture Q) b V k < d.expect (fun y ↦ step β (Q y) b V k) ↔
      (∃ y, 0 < d.pmf y ∧ keep β (Q y) V (k + 1) < b + keep β (Q y) V k) ∧
      (∃ y, 0 < d.pmf y ∧ b + keep β (Q y) V k < keep β (Q y) V (k + 1)) := by
  rw [← sub_pos, forecast_gain, lt_min_iff,
    positive_iff d (fun y ↦ step β (Q y) b V k - keep β (Q y) V (k + 1))
      (fun _ ↦ sub_nonneg.mpr (le_max_left _ _)),
    positive_iff d (fun y ↦ step β (Q y) b V k - (b + keep β (Q y) V k))
      (fun _ ↦ sub_nonneg.mpr (le_max_right _ _))]
  simp [step, sub_pos, lt_max_iff]

/-- One period remains after today. A last tonne will earn 2 or 8, equally likely.
With two tonnes today either decision can still leave one for tomorrow. -/
private def tomorrow (k : ℕ) (t : Bool) : ℝ := if k = 0 then 0 else if t then 8 else 2

private def gain (k : ℕ) : ℝ :=
  (FinDist.uniform (α := Bool)).expect (fun y ↦ step 1 (FinDist.pure y) 5 tomorrow k) -
    step 1 (FinDist.uniform.finMixture (fun y : Bool ↦ FinDist.pure y)) 5 tomorrow k

/-- At today's margin of 5 the forecast is worth 1.5 with one tonne and zero with two. -/
example : gain 0 = 3 / 2 ∧ gain 1 = 0 := by
  unfold gain
  rw [forecast_gain, forecast_gain]
  norm_num [step, keep, tomorrow, FinDist.expect_pure, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, show (Finset.univ : Finset Bool) = {true, false} by decide]

end MathEconLibExamples.Depletion
