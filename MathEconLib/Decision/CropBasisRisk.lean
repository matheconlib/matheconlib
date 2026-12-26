/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weather-index insurance for binary crop losses

The cell weights can be counts or probabilities. A trigger pays the same amount regardless
of actual farm damage. Correct negatives contribute zero. Premiums are excluded.
-/

@[expose] public section

namespace MathEconLib.CropBasisRisk

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Weighted squared mismatch with hits, false alarms and missed losses. -/
def risk (h f m loss pay : K) : K :=
  h * (loss - pay) ^ 2 + f * pay ^ 2 + m * loss ^ 2

/-- Conditional mean damage given a trigger. -/
def payout (h f loss : K) : K := h * loss / (h + f)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Missed losses and mixed trigger outcomes create separate irreducible costs. -/
theorem risk_decomposition {h f : K} (ht : h + f ≠ 0) (m loss pay : K) :
    risk h f m loss pay = (m + h * f / (h + f)) * loss ^ 2 +
      (h + f) * (pay - payout h f loss) ^ 2 := by
  unfold risk payout
  field_simp
  ring

/-- A positive trigger mass makes the fitted payout uniquely optimal. -/
theorem optimal_iff {h f : K} (ht : 0 < h + f) (m loss pay : K) :
    (∀ p, risk h f m loss pay ≤ risk h f m loss p) ↔ pay = payout h f loss := by
  constructor
  · intro hmin
    specialize hmin (payout h f loss)
    rw [risk_decomposition ht.ne', risk_decomposition ht.ne', sub_self, zero_pow (by decide),
      mul_zero, add_zero] at hmin
    by_contra hne
    exact (not_le_of_gt (lt_add_of_pos_right _ (mul_pos ht
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))))) hmin
  · rintro rfl p
    rw [risk_decomposition ht.ne', risk_decomposition ht.ne', sub_self, zero_pow (by decide),
      mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (sq_nonneg _))

/-- For physical masses and losses the unrestricted optimum is a feasible indemnity. -/
theorem payout_bounds {h f loss : K} (hh : 0 ≤ h) (hf : 0 ≤ f) (hl : 0 ≤ loss)
    (ht : 0 < h + f) : 0 ≤ payout h f loss ∧ payout h f loss ≤ loss := by
  refine ⟨div_nonneg (mul_nonneg hh hl) ht.le, (div_le_iff₀ ht).mpr ?_⟩
  linarith only [mul_nonneg hf hl]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- With no triggers the payout is unidentified. -/
theorem no_triggers (m loss pay : K) : risk 0 0 m loss pay = m * loss ^ 2 := by
  simp [risk]

example : payout (3 : ℚ) 1 100 = 75 ∧ risk (3 : ℚ) 1 1 100 75 = 17500 ∧
    risk (3 : ℚ) 1 1 100 100 = 20000 := by
  norm_num [payout, risk]

end MathEconLib.CropBasisRisk
