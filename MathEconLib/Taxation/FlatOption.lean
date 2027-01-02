/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.Schedule

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Choosing between a tax schedule and a flat rate

A taxpayer with other income `w ≥ 0` receives an extra income `d ≥ 0` and may tax it in one of two
ways: through the schedule `T`, on a base reduced to `a * d` (`0 ≤ a`, typically `a ≤ 1`), or at a
flat rate `τ` on the whole of `d`. `scheduleExtraCost T w a τ d = T (w + a * d) - T w - τ * d` is
the extra tax cost of the schedule relative to the flat option: positive values favor the flat
option, negative values the schedule, zero is indifference.

* `scheduleExtraCost_zero`: at `d = 0` the two options cost the same.
* `convexOn_scheduleExtraCost`: for a tax convex on the nonnegative incomes, the extra cost is
  convex in `d` on `d ≥ 0` (a convex function of an affine map, minus a linear term).
* The incomes where the schedule is weakly preferred, `{d ∈ Ici 0 | scheduleExtraCost … d ≤ 0}`,
  form a convex set (`convex_scheduleExtraCost_nonpos`, from Mathlib's `ConvexOn.convex_le`),
  hence an order-connected one (`ordConnected_scheduleExtraCost_nonpos`) containing `0`. So it is
  an initial interval of `Ici 0`, possibly unbounded, and ties are kept:
  if the schedule is weakly preferred at `d₂`, it is weakly preferred at every `d₁ ∈ [0, d₂]`
  (`scheduleExtraCost_nonpos_of_le`); once the flat option is strictly preferred, it stays so
  (`scheduleExtraCost_pos_of_le`).

No finite or unique switching point is claimed. With no tax and `τ = 1/2` the schedule is preferred
at every income, and with `T x = τ * x` and `a = 1` the two options tie everywhere; both cases are
worked out in `MathEconLibExamples.Taxation.FlatOption`. A finite crossing needs further
assumptions on `T`, `a` and `τ`.
-/

@[expose] public noncomputable section

namespace MathEconLib.Taxation

open Set

/-- The extra tax cost of taxing an extra income `d` through the schedule `T`, on the reduced base
`a * d` on top of other income `w`, relative to the flat rate `τ` on `d`. Positive values favor the
flat option. -/
def scheduleExtraCost (T : ℝ → ℝ) (w a τ d : ℝ) : ℝ := T (w + a * d) - T w - τ * d

variable {T : ℝ → ℝ} {w a τ : ℝ}

@[simp]
theorem scheduleExtraCost_zero : scheduleExtraCost T w a τ 0 = 0 := by
  simp [scheduleExtraCost]

/-- For a tax convex on the nonnegative incomes, the extra cost of the schedule is convex in the
extra income on `d ≥ 0`. -/
theorem convexOn_scheduleExtraCost (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (τ : ℝ) : ConvexOn ℝ (Ici 0) (scheduleExtraCost T w a τ) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) p q hp hq hpq ↦ ?_⟩
  have h := hT.2 (show w + a * x ∈ Ici 0 from add_nonneg hw (mul_nonneg ha hx))
    (show w + a * y ∈ Ici 0 from add_nonneg hw (mul_nonneg ha hy)) hp hq hpq
  have e : w + a * (p * x + q * y) = p * (w + a * x) + q * (w + a * y) := by
    linear_combination (-w) * hpq
  have hTw : p * T w + q * T w = T w := by rw [← add_mul, hpq, one_mul]
  simp only [smul_eq_mul] at h
  simp only [scheduleExtraCost, smul_eq_mul]
  rw [e]
  linarith

/-- The extra incomes for which the schedule is weakly preferred form a convex set. -/
theorem convex_scheduleExtraCost_nonpos (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (τ : ℝ) : Convex ℝ {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0} :=
  (convexOn_scheduleExtraCost hT hw ha τ).convex_le 0

/-- The extra incomes for which the schedule is weakly preferred form an order-connected set. -/
theorem ordConnected_scheduleExtraCost_nonpos (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (τ : ℝ) : {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0}.OrdConnected :=
  (convex_scheduleExtraCost_nonpos hT hw ha τ).ordConnected

/-- The preference set of the schedule is an initial interval of the nonnegative incomes: if the
schedule is weakly preferred at `d₂`, it is weakly preferred at every `d₁` between `0` and `d₂`.
Ties are kept, and the interval may be all of `Ici 0`. -/
theorem scheduleExtraCost_nonpos_of_le (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w) (ha : 0 ≤ a)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h : d₁ ≤ d₂) (h₂ : scheduleExtraCost T w a τ d₂ ≤ 0) :
    scheduleExtraCost T w a τ d₁ ≤ 0 :=
  ((ordConnected_scheduleExtraCost_nonpos hT hw ha τ).out
    (show (0 : ℝ) ∈ {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0} from
      ⟨mem_Ici.2 le_rfl, scheduleExtraCost_zero.le⟩)
    (show d₂ ∈ {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0} from
      ⟨mem_Ici.2 (hd₁.trans h), h₂⟩)
    ⟨hd₁, h⟩).2

/-- Once the flat option is strictly preferred, it stays strictly preferred at every larger extra
income. -/
theorem scheduleExtraCost_pos_of_le (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w) (ha : 0 ≤ a)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h : d₁ ≤ d₂) (h₁ : 0 < scheduleExtraCost T w a τ d₁) :
    0 < scheduleExtraCost T w a τ d₂ := by
  by_contra h₂
  exact not_le.2 h₁ (scheduleExtraCost_nonpos_of_le hT hw ha hd₁ h (not_lt.1 h₂))

end MathEconLib.Taxation
