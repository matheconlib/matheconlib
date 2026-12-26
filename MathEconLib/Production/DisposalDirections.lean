/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Production.ProfitObservations
import Mathlib.Tactic.Linarith

/-! # Disposal directions and bounded prices

The algebra of disposal uses neither topology nor an order on netputs.
-/

@[expose] public section

namespace MathEconLib.Production

variable {E T : Type*} [AddCommGroup E] [Module ℝ E]

/-- Feasible netputs remain feasible after discarding any nonnegative multiple of a
specified direction. -/
def AdmitsDisposal (Y D : Set E) : Prop :=
  ∀ ⦃y⦄, y ∈ Y → ∀ ⦃d⦄, d ∈ D → ∀ ⦃t : ℝ⦄, 0 ≤ t → y - t • d ∈ Y

/-- A bounded linear price is nonnegative on every direction that can be discarded
in arbitrary nonnegative multiples from a nonempty technology. -/
theorem nonneg_of_bounded_of_admitsDisposal {Y D : Set E} (hY : Y.Nonempty)
    (hD : AdmitsDisposal Y D) {p : E →ₗ[ℝ] ℝ} {b : ℝ}
    (hb : ∀ y ∈ Y, p y ≤ b) {d : E} (hd : d ∈ D) : 0 ≤ p d := by
  obtain ⟨y, hy⟩ := hY
  by_contra! hneg
  let t := (b - p y + 1) / (-p d)
  have ht : 0 ≤ t := div_nonneg (by linarith [hb y hy]) (by linarith)
  have hbound := hb _ (hD hy hd ht)
  rw [map_sub, map_smul, smul_eq_mul] at hbound
  have he : t * (-p d) = b - p y + 1 := div_mul_cancel₀ _ (by linarith)
  linarith

/-- A nonempty price-halfspace envelope admits disposal along precisely the directions
on which all its defining prices are nonnegative. -/
theorem admitsDisposal_observedHull_iff (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ)
    (D : Set E) (hne : (observedHull p v).Nonempty) :
    AdmitsDisposal (observedHull p v) D ↔ ∀ i, ∀ d ∈ D, 0 ≤ p i d := by
  constructor
  · intro h i d hd
    exact nonneg_of_bounded_of_admitsDisposal hne h (fun y hy ↦ hy i) hd
  · intro h y hy d hd t ht i
    rw [map_sub, map_smul, smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg ht (h i d hd))).trans (hy i)

end MathEconLib.Production
