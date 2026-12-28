/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefReturns
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capped process improvements at a common capital price

Use expenditure as the decision variable. With engineering cost c per unit,
the coefficients become k/c and f/c and the cap becomes c times the maximum
physical reduction. Marginal benefit per dollar can be compared across units.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

variable {k f x y c p u : ℝ}

/-- Changing units preserves the exact network valuation. -/
theorem gain_spend (k f x : ℝ) (hc : 0 < c) :
    gain (k / c) (f / c) (c * x) = gain k f x := by
  unfold gain
  rw [mul_right_comm c x, mul_div_cancel₀ _ hc.ne', mul_right_comm c x,
    mul_div_cancel₀ _ hc.ne', mul_comm k x, mul_comm f x]

/-- Marginal benefit at expenditure x. -/
noncomputable def marginal (k f x : ℝ) : ℝ := k / (1 + x * f) ^ 2

/-- At a price p, a project with room to expand cannot offer more than p
per extra dollar, and a funded project must offer at least p. -/
def Responds (k f u p x : ℝ) : Prop :=
  (x < u → marginal k f x ≤ p) ∧ (0 < x → p ≤ marginal k f x)

/-- A unit of engineering intensity costs c dollars. -/
theorem marginal_spend (k f x : ℝ) (hc : 0 < c) :
    marginal (k / c) (f / c) (c * x) = marginal k f x / c := by
  unfold marginal
  rw [mul_right_comm c x, mul_div_cancel₀ _ hc.ne', div_right_comm, mul_comm f x]

theorem marginal_nonneg (hk : 0 ≤ k) (f x : ℝ) : 0 ≤ marginal k f x :=
  div_nonneg hk (sq_nonneg _)

/-- The exact loss at price p splits into a cap or inactivity term and
a curvature term. Neither requires a derivative oracle. -/
theorem priced_gap (k p : ℝ) (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (gain k f x - p * x) - (gain k f y - p * y) =
      (marginal k f x - p) * (x - y) +
        marginal k f x * f * (y - x) ^ 2 / (1 + y * f) := by
  have h : 0 < 1 + x * f := by positivity
  have he : k = marginal k f x * (1 + x * f) ^ 2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')).symm
  rw [← sizing_gap hf hx hy he]
  ring

theorem priced_best (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ Set.Icc 0 u)
    (hy : y ∈ Set.Icc 0 u) (hr : Responds k f u p x) :
    gain k f y - p * y ≤ gain k f x - p * x := by
  rw [← sub_nonneg, priced_gap k p hf hx.1 hy.1]
  apply add_nonneg
  · rcases lt_trichotomy x y with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr.1 (h.trans_le hy.2)))
        (sub_nonpos.mpr h.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (hr.2 (hy.1.trans_lt h))) (sub_nonneg.mpr h.le)
  · exact div_nonneg (mul_nonneg (mul_nonneg (marginal_nonneg hk f x) hf) (sq_nonneg _))
      (add_nonneg zero_le_one (mul_nonneg hy.1 hf))

/-- For positive feedback and price, the unique response clips the
unconstrained square-root rule to the technical interval. -/
theorem response_iff (hk : 0 ≤ k) (hf : 0 < f) (hp : 0 < p) (hx : x ∈ Set.Icc 0 u) :
    Responds k f u p x ↔ x = min u (max 0 ((Real.sqrt (k / p) - 1) / f)) := by
  have hd : 0 < 1 + x * f := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 hf.le)
  have hl : marginal k f x ≤ p ↔ (Real.sqrt (k / p) - 1) / f ≤ x := by
    rw [marginal, div_le_iff₀ (sq_pos_of_pos hd), div_le_iff₀ hf,
      sub_le_iff_le_add, add_comm (x * f), Real.sqrt_le_left hd.le, div_le_iff₀ hp, mul_comm p]
  have hu : p ≤ marginal k f x ↔ x ≤ (Real.sqrt (k / p) - 1) / f := by
    rw [marginal, le_div_iff₀ (sq_pos_of_pos hd), le_div_iff₀ hf,
      le_sub_iff_add_le, add_comm (x * f), Real.le_sqrt hd.le (div_nonneg hk hp.le),
      le_div_iff₀ hp, mul_comm p]
  rw [Responds, hl, hu]
  constructor
  · rintro ⟨a, b⟩
    refine le_antisymm (le_min hx.2 ?_) ?_
    · rcases hx.1.eq_or_lt with e | e
      · exact le_max_of_le_left e.ge
      · exact le_max_of_le_right (b e)
    · rcases hx.2.eq_or_lt with e | e
      · exact min_le_of_left_le e.ge
      · exact min_le_of_right_le (max_le hx.1 (a e))
  · intro e
    constructor
    · intro h
      exact (le_max_right _ _).trans ((min_le_iff.mp e.ge).resolve_left h.not_ge)
    · intro h
      exact (le_max_iff.mp ((le_min_iff.mp e.le).2)).resolve_left h.not_ge

/-- Linear projects can absorb any residual budget at a tie. -/
theorem linear_iff (k u p x : ℝ) : Responds k 0 u p x ↔
    (x < u → k ≤ p) ∧ (0 < x → p ≤ k) := by
  simp [Responds, marginal]

/-- With free capital every project of positive exposure runs at its cap. -/
theorem free_iff (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ Set.Icc 0 u) :
    Responds k f u 0 x ↔ k = 0 ∨ x = u := by
  have hd : 0 < 1 + x * f := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 hf)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun hxu ↦ ?_, fun _ ↦ marginal_nonneg hk f x⟩⟩
  · rcases hx.2.eq_or_lt with e | e
    · exact Or.inr e
    · have hl := (div_le_iff₀ (sq_pos_of_pos hd)).mp (show k / (1 + x * f) ^ 2 ≤ 0 from h.1 e)
      exact Or.inl (le_antisymm (by simpa using hl) hk)
  · rcases h with rfl | rfl
    · simp [marginal]
    · exact (lt_irrefl _ hxu).elim

/-- The spending model is the actual network bill saving for any feasible
single input reduction, with the project's own cost per unit. -/
theorem network_spend {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I]
    {A : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    {i j : I} (hc : 0 < c) (hx : x ∈ Set.Icc 0 (c * A i j))
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    savingValue A (A - Matrix.single i j (x / c)) B p d =
      gain (exposure A B p d i j / c) ((1 - A)⁻¹ j i / c) x := by
  have hu : x / c ≤ A i j := (div_le_iff₀ hc).mpr ((mul_comm c (A i j)) ▸ hx.2)
  rw [single_value ha hp (div_nonneg hx.1 hc.le) hu, ← gain_spend _ _ _ hc,
    mul_div_cancel₀ _ hc.ne']

end MathEconLibExamples.Leontief
