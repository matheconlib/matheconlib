/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.Schedule
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic

import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Bracket schedules

A bracket schedule has thresholds `0 < t₀ < ⋯ < t_{k-1}` and `k + 1` marginal rates
`r₀, …, r_k`: income up to `t₀` is taxed at `r₀`, income in bracket `j + 1`, above `t_j`, at
`r_{j+1}`. `Brackets.tax` is its tax function, in hinge form: the bottom rate times income plus,
at each threshold, the change in marginal rate times the income above it,
`T x = r₀ * x + ∑ j, (r_{j+1} - r_j) * max (x - t_j) 0`.
The threshold constraints belong to the structure; rate signs, monotonicity and upper bounds enter
the theorems. Equal adjacent rates make a threshold economically irrelevant, so different bracket
data can give the same tax function.

The laws that certify the bracket meaning:

* no tax at zero income (`tax_zero`), continuity (`continuous_tax`);
* increments: between two incomes, tax rises by at most the largest rate, and at least the
  smallest, times the income increment (`tax_sub_tax_le`, `le_tax_sub_tax`). The proof writes the
  increment as a weighted sum of the rates, the weights being the parts of the increment that fall
  in each bracket; it needs no ordering of the rates.

Consequences for the shared API of `MathEconLib.Taxation.Schedule`:

* if every rate is below `1`, net income is strictly increasing (`strictMono_netIncome`), with no
  assumption that rates increase;
* if every rate is nonnegative, tax is nondecreasing and nonnegative on nonnegative incomes
  (`monotone_tax`, `tax_nonneg`);
* if the rates are nondecreasing, the tax is convex on nonnegative incomes (`convexOn_tax`), so the
  average-rate and splitting theorems of `MathEconLib.Taxation.Schedule` apply.

Not covered here: one-sided marginal rates at the thresholds as derivatives, and the exact
increment within a bracket.
-/

@[expose] public noncomputable section

namespace MathEconLib.Taxation

open Set

/-- A bracket schedule: `k` thresholds and `k + 1` marginal rates; bracket `j + 1` starts at
`threshold j`. -/
structure Brackets (k : ℕ) where
  /-- The income at which bracket `j + 1` starts. -/
  threshold : Fin k → ℝ
  /-- The marginal rate in bracket `j`. -/
  rate : Fin (k + 1) → ℝ
  threshold_pos : ∀ j, 0 < threshold j
  threshold_strictMono : StrictMono threshold

namespace Brackets

variable {k : ℕ} (b : Brackets k)

/-- The tax function of a bracket schedule, in hinge form. -/
def tax (x : ℝ) : ℝ :=
  b.rate 0 * x + ∑ j : Fin k, (b.rate j.succ - b.rate j.castSucc) * max (x - b.threshold j) 0

@[simp]
theorem tax_zero : b.tax 0 = 0 := by
  simp only [tax, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [zero_sub, max_eq_right (neg_nonpos.2 (b.threshold_pos j).le), mul_zero]

theorem continuous_tax : Continuous b.tax :=
  (continuous_const.mul continuous_id).add <| continuous_finset_sum _ fun _ _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

theorem tax_sub_tax (x y : ℝ) :
    b.tax y - b.tax x = b.rate 0 * (y - x) + ∑ j : Fin k, (b.rate j.succ - b.rate j.castSucc) *
      (max (y - b.threshold j) 0 - max (x - b.threshold j) 0) := by
  simp only [tax, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Summation by parts: `r₀ * A + ∑ j, (r_{j+1} - r_j) * d_j` is a weighted sum of the rates with
weights `A - d₀, d₀ - d₁, …, d_{k-1}`, nonnegative when `A ≥ d₀ ≥ ⋯ ≥ d_{k-1} ≥ 0`. -/
private theorem weighted_le : ∀ (k : ℕ) (r : Fin (k + 1) → ℝ) (d : Fin k → ℝ) (A ρ : ℝ),
    (∀ j, r j ≤ ρ) → Antitone d → (∀ j, 0 ≤ d j) → (∀ j, d j ≤ A) → 0 ≤ A →
    r 0 * A + ∑ j : Fin k, (r j.succ - r j.castSucc) * d j ≤ ρ * A
  | 0, r, _, A, ρ, hr, _, _, _, hA => by
    rw [Fin.sum_univ_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (hr 0) hA
  | k + 1, r, d, A, ρ, hr, hd, hd0, hdA, _ => by
    have ih := weighted_le k (fun j ↦ r j.succ) (fun j ↦ d j.succ) (d 0) ρ (fun j ↦ hr _)
      (fun i j hij ↦ hd (Fin.succ_le_succ_iff.2 hij)) (fun j ↦ hd0 _)
      (fun j ↦ hd (Fin.zero_le _)) (hd0 0)
    simp only [Fin.succ_castSucc] at ih
    have h1 : r 0 * (A - d 0) ≤ ρ * (A - d 0) :=
      mul_le_mul_of_nonneg_right (hr 0) (sub_nonneg.2 (hdA 0))
    rw [Fin.sum_univ_succ, Fin.castSucc_zero]
    linarith

private theorem hinge_sub_nonneg {x y t : ℝ} (hxy : x ≤ y) :
    0 ≤ max (y - t) 0 - max (x - t) 0 := by
  simp only [max_def]; split_ifs <;> linarith

private theorem hinge_sub_le {x y t : ℝ} (hxy : x ≤ y) :
    max (y - t) 0 - max (x - t) 0 ≤ y - x := by
  simp only [max_def]; split_ifs <;> linarith

private theorem hinge_sub_anti {x y s t : ℝ} (hxy : x ≤ y) (hst : s ≤ t) :
    max (y - t) 0 - max (x - t) 0 ≤ max (y - s) 0 - max (x - s) 0 := by
  simp only [max_def]; split_ifs <;> linarith

/-- Between two incomes, tax rises by at most `ρ` times the increment when every rate is at most
`ρ`. -/
theorem tax_sub_tax_le {ρ : ℝ} (hρ : ∀ j, b.rate j ≤ ρ) {x y : ℝ} (hxy : x ≤ y) :
    b.tax y - b.tax x ≤ ρ * (y - x) := by
  rw [tax_sub_tax]
  exact weighted_le k b.rate
    (fun j ↦ max (y - b.threshold j) 0 - max (x - b.threshold j) 0) (y - x) ρ hρ
    (fun i j hij ↦ hinge_sub_anti hxy (b.threshold_strictMono.monotone hij))
    (fun _ ↦ hinge_sub_nonneg hxy) (fun _ ↦ hinge_sub_le hxy) (sub_nonneg.2 hxy)

/-- Between two incomes, tax rises by at least `ρ` times the increment when every rate is at least
`ρ`. -/
theorem le_tax_sub_tax {ρ : ℝ} (hρ : ∀ j, ρ ≤ b.rate j) {x y : ℝ} (hxy : x ≤ y) :
    ρ * (y - x) ≤ b.tax y - b.tax x := by
  have h := weighted_le k (fun j ↦ -b.rate j)
    (fun j ↦ max (y - b.threshold j) 0 - max (x - b.threshold j) 0) (y - x) (-ρ)
    (fun j ↦ neg_le_neg (hρ j))
    (fun i j hij ↦ hinge_sub_anti hxy (b.threshold_strictMono.monotone hij))
    (fun _ ↦ hinge_sub_nonneg hxy) (fun _ ↦ hinge_sub_le hxy) (sub_nonneg.2 hxy)
  have e : ∑ j : Fin k, (-b.rate j.succ - -b.rate j.castSucc) *
      (max (y - b.threshold j) 0 - max (x - b.threshold j) 0) =
      -∑ j : Fin k, (b.rate j.succ - b.rate j.castSucc) *
        (max (y - b.threshold j) 0 - max (x - b.threshold j) 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  beta_reduce at h
  rw [tax_sub_tax]
  rw [e] at h
  linarith

/-- No tax trap: if every marginal rate is below `1`, tax rises by less than income. The rates
need not increase. -/
theorem tax_sub_tax_lt (h : ∀ j, b.rate j < 1) {x y : ℝ} (hxy : x < y) :
    b.tax y - b.tax x < y - x := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ b.rate Finset.univ_nonempty
  calc b.tax y - b.tax x ≤ b.rate j₀ * (y - x) :=
        b.tax_sub_tax_le (fun j ↦ hj₀ j (Finset.mem_univ j)) hxy.le
    _ < y - x := mul_lt_of_lt_one_left (sub_pos.2 hxy) (h j₀)

/-- No tax trap: if every marginal rate is below `1`, earning more leaves more after tax. -/
theorem strictMono_netIncome (h : ∀ j, b.rate j < 1) : StrictMono (netIncome b.tax) :=
  fun _ _ hxy ↦ netIncome_lt_netIncome_iff.2 (b.tax_sub_tax_lt h hxy)

theorem monotone_tax (h : ∀ j, 0 ≤ b.rate j) : Monotone b.tax := fun _ _ hxy ↦ by
  have := b.le_tax_sub_tax (ρ := 0) h hxy
  linarith

theorem tax_nonneg (h : ∀ j, 0 ≤ b.rate j) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ b.tax x :=
  b.tax_zero ▸ b.monotone_tax h hx

/-- With nondecreasing marginal rates, the tax is convex on nonnegative incomes. -/
theorem convexOn_tax (h : Monotone b.rate) : ConvexOn ℝ (Ici 0) b.tax := by
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) fun x ↦ b.rate 0 * x :=
    ⟨convex_Ici 0, fun x _ y _ a c _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have hinge : ∀ j : Fin k, ConvexOn ℝ (Ici (0 : ℝ))
      fun x ↦ (b.rate j.succ - b.rate j.castSucc) * max (x - b.threshold j) 0 := by
    intro j
    have hmax : ConvexOn ℝ (Ici (0 : ℝ)) fun x ↦ max (x - b.threshold j) 0 :=
      ⟨convex_Ici 0, fun x _ y _ a c ha hc hac ↦ by
        obtain rfl : c = 1 - a := by linarith
        simp only [smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (x - b.threshold j) 0) ha
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (y - b.threshold j) 0) hc
        have h3 := mul_nonneg ha (le_max_right (x - b.threshold j) 0)
        have h4 := mul_nonneg hc (le_max_right (y - b.threshold j) 0)
        exact max_le (by linarith) (by linarith)⟩
    simpa only [smul_eq_mul] using
      hmax.smul (sub_nonneg.2 (h (Fin.castSucc_le_succ j)))
  have hsum : ConvexOn ℝ (Ici (0 : ℝ)) (∑ j : Fin k,
      fun x ↦ (b.rate j.succ - b.rate j.castSucc) * max (x - b.threshold j) 0) :=
    Finset.sum_induction _ (fun f ↦ ConvexOn ℝ (Ici (0 : ℝ)) f) (fun _ _ hf hg ↦ hf.add hg)
      (convexOn_const 0 (convex_Ici 0)) fun j _ ↦ hinge j
  have e : b.tax = (fun x ↦ b.rate 0 * x) + ∑ j : Fin k,
      fun x ↦ (b.rate j.succ - b.rate j.castSucc) * max (x - b.threshold j) 0 := by
    ext x
    simp [tax, Finset.sum_apply]
  rw [e]
  exact hlin.add hsum

end Brackets

end MathEconLib.Taxation
