/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heat recovery and the retrofit decision

In one operating period, one unit of compatible recovered heat displaces one unit
each of heating and cooling utilities. The process engineer supplies the usable
hot and cold duties after temperature restrictions. Investment costs are charged
on the same time basis. No thermodynamic feasibility is inferred from raw loads.
-/

@[expose] public section

namespace MathEconLibExamples.HeatRecovery

open MathEconLib MathEconLib.Preferences

/-- A built exchanger of size `k` can transfer duty `r` within all three limits. -/
def feasible (hot cold cap : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ cap ∧ z.2 ≤ hot ∧ z.2 ≤ cold}

/-- Utility savings net of operating cost per unit transferred, capacity and setup. -/
noncomputable def gain (margin rate fee : ℝ) (z : ℝ × ℝ) : ℝ :=
  margin * z.2 - rate * z.1 - fee

/-- Maximum compatible duty including the site's installation limit. -/
noncomputable def limit (hot cold cap : ℝ) : ℝ := min cap (min hot cold)

variable {hot cold cap margin rate fee : ℝ} {z : ℝ × ℝ}

/-- Unused capacity and unexploited recovery have separate prices. -/
theorem gap (margin rate fee r : ℝ) (z : ℝ × ℝ) :
    gain margin rate fee (r, r) - gain margin rate fee z =
      (margin - rate) * (r - z.2) + rate * (z.1 - z.2) := by
  simp only [gain]
  ring

theorem duty_le (hz : z ∈ feasible hot cold cap) : z.2 ≤ limit hot cold cap :=
  le_min (hz.2.1.trans hz.2.2.1) (le_min hz.2.2.2.1 hz.2.2.2.2)

/-- Installing exactly the recoverable duty is optimal among built systems
when the operating margin covers the capacity charge. -/
theorem full_optimal (hl : 0 ≤ limit hot cold cap) (hr : 0 ≤ rate) (hm : rate ≤ margin)
    (fee : ℝ) :
    (limit hot cold cap, limit hot cold cap) ∈
      Choice.maximizers (Preference.ofUtility (gain margin rate fee)) (feasible hot cold cap) := by
  rw [Choice.mem_maximizers_ofUtility]
  have h := le_min_iff.mp (le_refl (limit hot cold cap))
  refine ⟨⟨hl, le_rfl, h.1, le_min_iff.mp h.2⟩, fun y hy ↦ ?_⟩
  apply sub_nonneg.mp
  rw [gap]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (duty_le hy)))
    (mul_nonneg hr (sub_nonneg.mpr hy.2.1))

/-- Exact strict adoption test against no investment, including low margins. -/
theorem profitable_iff (hl : 0 ≤ limit hot cold cap) (hr : 0 ≤ rate) (hf : 0 ≤ fee) :
    (∃ y ∈ feasible hot cold cap, 0 < gain margin rate fee y) ↔
      fee < (margin - rate) * limit hot cold cap := by
  constructor
  · rintro ⟨y, hy, h⟩
    have hnet : fee < (margin - rate) * y.2 := by
      unfold gain at h
      nlinarith [mul_le_mul_of_nonneg_left hy.2.1 hr]
    have hm : 0 ≤ margin - rate := by
      by_contra! hn
      exact (hf.trans_lt hnet).not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hy.1)
    exact hnet.trans_le (mul_le_mul_of_nonneg_left (duty_le hy) hm)
  · intro h
    have hlim := le_min_iff.mp (le_refl (limit hot cold cap))
    refine ⟨(_, limit hot cold cap), ⟨hl, le_rfl, hlim.1, le_min_iff.mp hlim.2⟩, ?_⟩
    simp only [gain]
    linarith

/-- The cold demand binds. At a fee of 12 the retrofit can only break even. -/
example : ¬ ∃ z ∈ feasible 9 4 7, 0 < gain 5 2 12 z := by
  rw [profitable_iff] <;> norm_num [limit, min_def]

end MathEconLibExamples.HeatRecovery
