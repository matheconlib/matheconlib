/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Temporary suspension under uncertain recovery

A risk-neutral firm can exit or continue at known values, or pay a carrying cost
to suspend and receive a payoff only on recovery. All actions considered are feasible.
The firm compares suspension with the better fixed alternative. The uncertain input
is the recovery probability, not the realized outcome (issue #1267).

A weight is the probability of choosing suspension before learning the recovery rate.
Regret compares expected payoffs with a decision maker who knows that rate. The
endpoint test also covers pure decisions and degenerate intervals.
-/

@[expose] public section

namespace MathEconLib.Decision.BusinessContinuity

/-- Suspension beats or ties both fixed options exactly above this recovery threshold. -/
theorem suspension_iff (p payoff cost exitValue operating : ℝ) (h : 0 < payoff) :
    (exitValue ≤ p * payoff - cost ∧ operating ≤ p * payoff - cost) ↔
      (max exitValue operating + cost) / payoff ≤ p := by
  rw [← max_le_iff, div_le_iff₀ h, le_sub_iff_add_le]

/-- Regret relative to the better option when suspension has net advantage `g`. -/
def regret (w g : ℝ) : ℝ := max 0 g - w * g

/-- The worst regret over a recovery interval is controlled by two endpoint losses.
Here `hurdle` is the carrying cost plus the better fixed value. -/
theorem regret_bound_iff {a b w payoff : ℝ} (hurdle cap : ℝ) (hab : a ≤ b)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ payoff) :
    (∀ p ∈ Set.Icc a b, regret w (p * payoff - hurdle) ≤ cap) ↔
      max (w * (hurdle - a * payoff)) ((1 - w) * (b * payoff - hurdle)) ≤ cap := by
  simp only [regret, sub_le_iff_le_add, max_le_iff]
  constructor
  · intro h
    constructor
    · linarith only [(h a ⟨le_rfl, hab⟩).1]
    · linarith only [(h b ⟨hab, le_rfl⟩).2]
  · rintro ⟨hl, hu⟩ p ⟨ha, hb⟩
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hr) hw.1]
    · linarith only [hu, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hr)
        (sub_nonneg.mpr hw.2)]

/-- With downside `d` and upside `u` both positive, the balancing weight is interior. -/
theorem balancingWeight_mem {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    u / (d + u) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hu (add_pos hd hu), (div_lt_one (add_pos hd hu)).mpr (by linarith)⟩

/-- The sharp minimax regret cap is met at exactly one weight. Substitute
`d = hurdle - a * payoff` and `u = b * payoff - hurdle` in the endpoint test. -/
theorem minimax_iff {d u : ℝ} (hd : 0 < d) (hu : 0 < u) (w : ℝ) :
    max (w * d) ((1 - w) * u) ≤ d * u / (d + u) ↔ w = u / (d + u) := by
  have h := add_pos hd hu
  rw [max_le_iff, le_div_iff₀ h, le_div_iff₀ h, eq_div_iff h.ne']
  constructor
  · rintro ⟨hl, hr⟩
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ hd
      linarith only [hl]
    · apply le_of_mul_le_mul_left _ hu
      linarith only [hr]
  · intro he
    constructor
    · linarith only [congrArg (fun z => d * z) he]
    · linarith only [congrArg (fun z => u * z) he]

/-- No weight improves on the balancing cap, even if weights outside the unit
interval are allowed in the endpoint expression. -/
theorem minimax_lower {d u : ℝ} (hd : 0 < d) (hu : 0 < u) (w : ℝ) :
    d * u / (d + u) ≤ max (w * d) ((1 - w) * u) := by
  by_contra! h
  have he := (minimax_iff hd hu w).mp h.le
  have hl := (max_lt_iff.mp h).1
  rw [he, div_mul_eq_mul_div, mul_comm u d] at hl
  exact lt_irrefl _ hl

/-- For the recovery model, the unique policy meeting the sharp cap when the
interval straddles break-even is the interior balancing policy. -/
theorem optimal_suspension_weight_iff {a b w payoff hurdle : ℝ}
    (hab : a ≤ b) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ payoff)
    (hd : a * payoff < hurdle) (hu : hurdle < b * payoff) :
    let d := hurdle - a * payoff
    let u := b * payoff - hurdle
    (∀ p ∈ Set.Icc a b, regret w (p * payoff - hurdle) ≤ d * u / (d + u)) ↔
      w = u / (d + u) :=
  (regret_bound_iff hurdle _ hab hw hr).trans
    (minimax_iff (sub_pos.mpr hd) (sub_pos.mpr hu) w)

end MathEconLib.Decision.BusinessContinuity
