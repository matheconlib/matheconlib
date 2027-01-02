/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Irrigation upgrades and basin depletion

Diversion and recoverable return flow are measured per acre in the same basin and period.
Acreage is a continuous choice. The comparison is an accounting test for a proposed expansion.
-/

@[expose] public section

namespace MathEconLib.IrrigationRebound

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Total diversion falls but total depletion rises. The first triple describes the old farm. -/
def Reversal (a d r b e s : K) : Prop :=
  b * e < a * d ∧ a * (d - r) < b * (e - s)

/-- The two break-even acreages are excluded because both comparisons are strict. -/
theorem reversal_iff {a d r b e s : K} (he : 0 < e) (hs : s < e) :
    Reversal a d r b e s ↔ a * (d - r) / (e - s) < b ∧ b < a * d / e := by
  rw [Reversal, div_lt_iff₀ (sub_pos.mpr hs), lt_div_iff₀ he, and_comm]

/-- The district can see a reversal at some positive acreage exactly when the fraction
of each diverted unit that returns to the basin falls. -/
theorem exists_reversal_iff {a d r e s : K} (ha : 0 < a) (hd : 0 < d) (hr : r < d)
    (he : 0 < e) (hs : s < e) :
    (∃ b, 0 < b ∧ Reversal a d r b e s) ↔ s / e < r / d := by
  have gap : a * (d - r) / (e - s) < a * d / e ↔ s / e < r / d := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hs) he, div_lt_div_iff₀ he hd,
      mul_assoc a (d - r), mul_assoc a d, mul_lt_mul_iff_right₀ ha]
    constructor <;> intro h <;> linarith
  rw [← gap]
  constructor
  · rintro ⟨b, _, hb⟩
    obtain ⟨hl, hu⟩ := (reversal_iff he hs).mp hb
    exact hl.trans hu
  · intro h
    have hl := div_pos (mul_pos ha (sub_pos.mpr hr)) (sub_pos.mpr hs)
    refine ⟨(a * (d - r) / (e - s) + a * d / e) / 2, ?_, (reversal_iff he hs).mpr ?_⟩
    · linarith
    · constructor <;> linarith

-- The reversal interval is exactly (120, 125).
example : Reversal (100 : ℚ) 10 4 122 8 3 ∧ ¬ Reversal (100 : ℚ) 10 4 120 8 3 ∧
    ¬ Reversal (100 : ℚ) 10 4 125 8 3 := by
  norm_num [Reversal]

example : ¬ ∃ b, 0 < b ∧ Reversal (100 : ℚ) 10 0 b 8 0 := by
  rw [exists_reversal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end MathEconLib.IrrigationRebound
