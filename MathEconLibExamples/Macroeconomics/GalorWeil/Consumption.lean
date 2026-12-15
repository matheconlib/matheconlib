/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual consumption and the income frontier

Equations (7) and (10) imply a constant consumption floor on the constrained branch.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

def consumption (P : Model) (s : State) := z P s * (1 - births P s * cost P (school P s))

/-- Potential income can grow while actual consumption stays fixed. -/
theorem consumption_formula {P : Model} {s : State} (hr : P.Regular) (hv : viable P s) :
    consumption P s = max P.c ((1 - P.γ) * z P s) := by
  have hz := hr.2.2.2.2.1.trans hv.2.2.2.2
  have hk := (positive hr hv).2.1
  rw [consumption, births, div_mul_cancel₀ _ hk.ne',time]
  rcases le_total P.γ (1 - P.c / z P s) with h|h
  · rw [min_eq_left h, max_eq_right (by
      have ht := (div_le_iff₀ hz).mp (show P.c / z P s ≤ 1 - P.γ by linarith)
      exact ht), mul_comm]
  · rw [min_eq_right h, max_eq_left (by
      exact (le_div_iff₀ hz).mp (show 1 - P.γ ≤ P.c / z P s by linarith))]
    field_simp
    ring

theorem consumption_at_floor {P : Model} {s : State} (hr : P.Regular) (hv : viable P s)
    (hz : z P s ≤ frontier P) : consumption P s = P.c := by
  rw [consumption_formula hr hv, max_eq_left]
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr hr.2.2.2.1)).mp hz

lemma time_eq_high {P : Model} (hr : P.Regular) {y : ℝ} (hy : 0 < y)
    (hhi : frontier P ≤ y) : time P y = P.γ :=
  min_eq_left ((frontier_iff hr hy).mp hhi)

end MathEconLibExamples.Macroeconomics.GalorWeil
end
