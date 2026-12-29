/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Two forecasts worth two together and zero separately. -/

set_option linter.privateModule false

open MathEconLib.Mechanism.ForecastRepair

-- A joint purchase bonus alone leaves the coordination failure intact.
example (z : ℝ) (hz : 0 ≤ z) : ¬ Reliable 0 0 (2 + z) 0 := by
  rw [one_sided le_rfl (by linarith) le_rfl]
  simp

-- One credible unit suffices at every tolerance below one.
example (e : ℝ) (he : 0 ≤ e) : Reliable 1 0 2 e ↔ e < 1 := by
  rw [one_sided (by norm_num) (by norm_num) he]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, by linarith⟩

-- Overshooting the upper endpoint can leave only one report purchased.
example : ¬ Reliable (3 / 2) 0 2 (1 / 2) := by
  rw [one_sided (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- At the boundary a positive joint payment is required but has no minimum.
example (z : ℝ) : Implements 2 1 2 z ↔ 0 < z ∧ z ≤ 2 := by
  rw [implements_iff (by norm_num)]
  constructor
  · rintro ⟨_, h, _, hz⟩
    exact ⟨by linarith, h⟩
  · rintro ⟨h, hz⟩
    exact ⟨h.le, hz, by norm_num, by linarith⟩
