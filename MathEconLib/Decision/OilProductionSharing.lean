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
# Oil production sharing after capped cost recovery

All amounts use one revenue unit. The contractor recovers eligible costs up to a cap,
then receives a fraction of residual revenue. The government requires a minimum receipt.
This single-period calculation excludes carry-forward and investment responses.
-/

@[expose] public section

namespace MathEconLib.OilProductionSharing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Both parties participate at a permissible contractor share of profit oil. -/
def Acceptable (revenue cost cap floor share : K) : Prop :=
  0 ≤ share ∧ share ≤ 1 ∧
    cost ≤ min cost cap + share * (revenue - min cost cap) ∧
    floor ≤ (1 - share) * (revenue - min cost cap)

/-- The lower endpoint covers unrecovered cost. The upper protects public receipts. -/
theorem acceptable_iff {r c k g s : K} (hg : 0 ≤ g) (hr : min c k < r) :
    Acceptable r c k g s ↔
      (c - min c k) / (r - min c k) ≤ s ∧ s ≤ 1 - g / (r - min c k) := by
  have hd := sub_pos.mpr hr
  have hl := div_nonneg (sub_nonneg.mpr (min_le_left c k)) hd.le
  have hu := div_nonneg hg hd.le
  constructor
  · rintro ⟨_, _, hc, hf⟩
    exact ⟨(div_le_iff₀ hd).mpr (by linarith only [hc]),
      le_sub_comm.mpr ((div_le_iff₀ hd).mpr hf)⟩
  · rintro ⟨hc, hf⟩
    refine ⟨hl.trans hc, hf.trans (sub_le_self _ hu), ?_, ?_⟩
    · linarith only [(div_le_iff₀ hd).mp hc]
    · exact (div_le_iff₀ hd).mp (le_sub_comm.mp hf)

/-- A cap affects bargaining over shares but cannot change the feasibility test.
At zero residual, no division is needed. -/
theorem exists_acceptable_iff {r c k g : K} (hg : 0 ≤ g) :
    (∃ s, Acceptable r c k g s) ↔ c + g ≤ r := by
  constructor
  · rintro ⟨s, _, _, hc, hf⟩
    linarith only [hc, hf]
  · intro h
    have hm := min_le_left c k
    rcases lt_or_ge (min c k) r with hr | hr
    · refine ⟨(c - min c k) / (r - min c k), (acceptable_iff hg hr).mpr ⟨le_rfl, ?_⟩⟩
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (sub_pos.mpr hr)]
      linarith
    · refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩ <;> simp only [zero_mul, add_zero,
        sub_zero, one_mul] <;> linarith

example (s : ℚ) : Acceptable 100 60 40 30 s ↔ 1 / 3 ≤ s ∧ s ≤ 1 / 2 := by
  rw [acceptable_iff (by norm_num) (by norm_num)]
  norm_num

example (s : ℚ) : Acceptable 60 60 80 0 s ↔ 0 ≤ s ∧ s ≤ 1 := by
  norm_num [Acceptable]

end MathEconLib.OilProductionSharing
