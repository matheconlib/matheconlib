/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefInnovation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Diminishing returns and sizing a process improvement

For a single coefficient cut, k is the original exposure and f is the
feedback entry of the original inverse. Equal additional cuts yield
strictly less only if exposure and feedback are both positive.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

variable {k f x y s : ℝ}

private theorem denom (hf : 0 ≤ f) (hx : 0 ≤ x) : 0 < 1 + x * f :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx hf)

/-- Exact value of a further reduction, valid also at zero feedback. -/
theorem gain_increment (k : ℝ) (hf : 0 ≤ f) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    gain k f (x + s) - gain k f x =
      s * k / ((1 + x * f) * (1 + (x + s) * f)) := by
  have h₁ := denom hf hx
  have h₂ := denom hf (add_nonneg hx hs)
  unfold gain
  field_simp
  ring

/-- Equal additional reductions have weakly decreasing benefit. -/
theorem diminishing (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    gain k f (y + s) - gain k f y ≤ gain k f (x + s) - gain k f x := by
  rw [gain_increment k hf (hx.trans hxy) hs, gain_increment k hf hx hs]
  apply div_le_div_of_nonneg_left (mul_nonneg hs hk)
    (mul_pos (denom hf hx) (denom hf (add_nonneg hx hs)))
  exact mul_le_mul (by gcongr) (by gcongr) (denom hf (add_nonneg hx hs)).le
    (denom hf (hx.trans hxy)).le

/-- A positive increment from a strictly later starting point is worth
strictly less exactly when both the feedback and the initial value are positive. -/
theorem strict_diminishing_iff (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : 0 ≤ x) (hxy : x < y)
    (hs : 0 < s) :
    gain k f (y + s) - gain k f y < gain k f (x + s) - gain k f x ↔
      0 < k ∧ 0 < f := by
  constructor
  · intro h
    constructor
    · exact hk.lt_of_ne fun e ↦ by simp [← e, gain] at h
    · exact hf.lt_of_ne fun e ↦ by simp [← e, gain, add_mul] at h
  · rintro ⟨h₁, h₂⟩
    rw [gain_increment k hf (hx.trans hxy.le) hs.le, gain_increment k hf hx hs.le]
    apply div_lt_div_of_pos_left (mul_pos hs h₁)
      (mul_pos (denom hf hx) (denom hf (add_nonneg hx hs.le)))
    exact (mul_lt_mul_of_pos_right (show 1 + x * f < 1 + y * f by gcongr)
      (denom hf (add_nonneg hx hs.le))).trans_le
      (mul_le_mul_of_nonneg_left (by gcongr) (denom hf (hx.trans hxy.le)).le)

/-- If marginal value at x equals the unit engineering cost c, this is the
exact net surplus lost by choosing y instead. -/
theorem sizing_gap {c : ℝ} (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (matchCost : k = c * (1 + x * f) ^ 2) :
    (gain k f x - c * x) - (gain k f y - c * y) =
      c * f * (y - x) ^ 2 / (1 + y * f) := by
  have h₁ := denom hf hx
  have h₂ := denom hf hy
  rw [matchCost]
  unfold gain
  field_simp
  ring

open Matrix

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I]
  {A : Matrix I I ℝ} {B : Matrix R I ℝ} {p : R → ℝ} {d : I → ℝ} {i j : I}

/-- Strict diminishing returns for the actual network bill reductions. -/
theorem cut_diminishing_iff (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hb : ∀ r k, 0 ≤ B r k) (hpr : 0 ≤ p) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxy : x < y) (hs : 0 < s) (hc : y + s ≤ A i j) :
    let V := fun z ↦ savingValue A (A - single i j z) B p d
    V (y + s) - V y < V (x + s) - V x ↔
      0 < exposure A B p d i j ∧ 0 < (1 - A)⁻¹ j i := by
  dsimp only
  have hy := hx.trans hxy.le
  rw [single_value ha hp (add_nonneg hy hs.le) hc,
    single_value ha hp hy (show y ≤ A i j by linarith),
    single_value ha hp (add_nonneg hx hs.le) (show x + s ≤ A i j by linarith),
    single_value ha hp hx (show x ≤ A i j by linarith)]
  exact strict_diminishing_iff (exposure_nonneg ha hp hb hpr hd i j)
    (((inverse_iff ha).mp hp).2 j i) hx hxy hs

/-- A verified interior retrofit size beats every other feasible size by
an explicit amount. The certificate also permits a boundary solution. -/
theorem optimal_cut {c : ℝ} (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hc : 0 ≤ c) (hx : x ∈ Set.Icc 0 (A i j))
    (matchCost : exposure A B p d i j = c * (1 + x * (1 - A)⁻¹ j i) ^ 2) :
    IsMaxOn (fun z ↦ savingValue A (A - single i j z) B p d - c * z)
      (Set.Icc 0 (A i j)) x := by
  intro y hy
  change savingValue A (A - single i j y) B p d - c * y ≤
    savingValue A (A - single i j x) B p d - c * x
  have hf := ((inverse_iff ha).mp hp).2 j i
  rw [single_value ha hp hy.1 hy.2, single_value ha hp hx.1 hx.2, ← sub_nonneg,
    sizing_gap hf hx.1 hy.1 matchCost]
  exact div_nonneg (mul_nonneg (mul_nonneg hc hf) (sq_nonneg _)) (denom hf hy.1).le

/-- For the two-sector exposure 560 and feedback 2/3, the first quarter
unit saves 120, the second 90. At zero feedback the two gains coincide. -/
example :
    gain 560 (2 / 3) (1 / 4) = 120 ∧
    gain 560 (2 / 3) (1 / 2) - gain 560 (2 / 3) (1 / 4) = 90 ∧
    gain 560 0 (1 / 2) - gain 560 0 (1 / 4) = gain 560 0 (1 / 4) := by
  norm_num [gain]

end MathEconLibExamples.Leontief
