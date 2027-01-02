/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib

/-! Pins of the schedule-or-flat-rate statements through the umbrella import. -/

public section

namespace MathEconLibTest.Taxation.FlatOption

open Set MathEconLib.Taxation

theorem scheduleExtraCost_pin (T : ℝ → ℝ) (w a τ d : ℝ) :
    scheduleExtraCost T w a τ d = T (w + a * d) - T w - τ * d :=
  rfl

theorem scheduleExtraCost_zero_pin {T : ℝ → ℝ} {w a τ : ℝ} : scheduleExtraCost T w a τ 0 = 0 :=
  scheduleExtraCost_zero

theorem convexOn_scheduleExtraCost_pin {T : ℝ → ℝ} {w a : ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (τ : ℝ) : ConvexOn ℝ (Ici 0) (scheduleExtraCost T w a τ) :=
  convexOn_scheduleExtraCost hT hw ha τ

theorem convex_scheduleExtraCost_nonpos_pin {T : ℝ → ℝ} {w a : ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (τ : ℝ) :
    Convex ℝ {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0} :=
  convex_scheduleExtraCost_nonpos hT hw ha τ

theorem ordConnected_scheduleExtraCost_nonpos_pin {T : ℝ → ℝ} {w a : ℝ}
    (hT : ConvexOn ℝ (Ici 0) T) (hw : 0 ≤ w) (ha : 0 ≤ a) (τ : ℝ) :
    {d ∈ Ici (0 : ℝ) | scheduleExtraCost T w a τ d ≤ 0}.OrdConnected :=
  ordConnected_scheduleExtraCost_nonpos hT hw ha τ

theorem scheduleExtraCost_nonpos_of_le_pin {T : ℝ → ℝ} {w a τ : ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (hw : 0 ≤ w) (ha : 0 ≤ a) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h : d₁ ≤ d₂)
    (h₂ : scheduleExtraCost T w a τ d₂ ≤ 0) : scheduleExtraCost T w a τ d₁ ≤ 0 :=
  scheduleExtraCost_nonpos_of_le hT hw ha hd₁ h h₂

theorem scheduleExtraCost_pos_of_le_pin {T : ℝ → ℝ} {w a τ : ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (hw : 0 ≤ w) (ha : 0 ≤ a) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h : d₁ ≤ d₂)
    (h₁ : 0 < scheduleExtraCost T w a τ d₁) : 0 < scheduleExtraCost T w a τ d₂ :=
  scheduleExtraCost_pos_of_le hT hw ha hd₁ h h₁

#print axioms scheduleExtraCost_pos_of_le

end MathEconLibTest.Taxation.FlatOption

end
