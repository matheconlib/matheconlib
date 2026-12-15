/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Autonomous innovation and environmental pressure

The activation function specializes Galor's autonomous-innovation channel to
`p = q = 2`, `θ = 1`, and `χ = 1`. Absolute capability `M` crosses a fixed
threshold `T`, while relative capability `M / A` determines potential innovation.
The threshold is a parameter here. Its construction as the maximum of the
indispensable research-task requirements in equation (8) is not formalized.

The extension introduces environmental pressure. Per-person pressure `d` times
population `L` is reduced by clean innovation of efficacy `η`, and net compute
footprint `C` is added. The comparison permits population to respond to AI.
These results concern this channel and extension, rather than the CES growth
aggregator or a solution of research-time allocation.

## References

Oded Galor (2026), *The Third Great Transition: From Human-Bound to Autonomous
AI-Driven Innovation*, CESifo Working Paper 13163, equations (8)–(9) and the
activation function in Section 2.2.4.
<https://www.ifo.de/DocDL/cesifo1_wp13163.pdf>
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

/-- Operational share of autonomous innovation, with `p = q = 2`. -/
def activation (T M : ℝ) : ℝ :=
  if M ≤ T then 0 else (1 - (T / M) ^ 2) ^ 2

/-- Effective autonomous innovation, with elasticity and productivity equal to one. -/
def autonomous (T M A : ℝ) : ℝ := activation T M * (M / A)

/-- Environmental-pressure extension with clean innovation and a net compute footprint. -/
def pressure (d L η I C : ℝ) : ℝ := d * L / (1 + η * I) + C

theorem activation_nonneg (T M : ℝ) : 0 ≤ activation T M := by
  unfold activation
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem autonomous_nonneg {T M A : ℝ} (hM : 0 ≤ M) (hA : 0 < A) :
    0 ≤ autonomous T M A :=
  mul_nonneg (activation_nonneg T M) (div_nonneg hM hA.le)

theorem autonomous_eq_zero_of_le {T M A : ℝ} (h : M ≤ T) :
    autonomous T M A = 0 := by
  simp [autonomous, activation, h]

/-- Positive effective innovation requires strict crossing of the threshold. -/
theorem autonomous_pos_iff {T M A : ℝ} (hT : 0 ≤ T) (hA : 0 < A) :
    0 < autonomous T M A ↔ T < M := by
  constructor
  · intro h
    by_contra hn
    rw [autonomous_eq_zero_of_le (le_of_not_gt hn)] at h
    exact lt_irrefl _ h
  · intro h
    have hM : 0 < M := lt_of_le_of_lt hT h
    have hr0 : 0 ≤ T / M := div_nonneg hT hM.le
    have hr1 : T / M < 1 := (div_lt_one hM).mpr h
    have hs : 0 < 1 - (T / M) ^ 2 := by nlinarith
    simp only [autonomous, activation, ite_eq_right (not_le_of_gt h)]
    exact mul_pos (sq_pos_of_pos hs) (div_pos hM hA)

/-- At any fixed relative capability, both prethreshold levels give zero flow.
No positivity of the frontier is needed for this purely algebraic conclusion. -/
theorem autonomous_fixed_relative_flat {T m A₁ A₂ : ℝ}
    (h₁ : m * A₁ ≤ T) (h₂ : m * A₂ ≤ T) :
    autonomous T (m * A₁) A₁ = autonomous T (m * A₂) A₂ := by
  rw [autonomous_eq_zero_of_le h₁, autonomous_eq_zero_of_le h₂]

theorem pressure_nonneg {d L η I C : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hi : 0 ≤ I) (hC : 0 ≤ C) :
    0 ≤ pressure d L η I C := by
  unfold pressure
  positivity

theorem pressure_le_iff {d L η I C B : ℝ} (hη : 0 ≤ η) (hi : 0 ≤ I) :
    pressure d L η I C ≤ B ↔ d * L ≤ (B - C) * (1 + η * I) := by
  have hden : 0 < 1 + η * I := by positivity
  rw [pressure, ← le_sub_iff_add_le, div_le_iff₀ hden]

/-- With no autonomous innovation and no compute footprint, pressure is `d * L`. -/
theorem pressure_no_ai (d L η : ℝ) : pressure d L η 0 0 = d * L := by
  simp [pressure]

/-- Clean-innovation savings must exceed the population-response and compute costs.
The comparison uses the possibly different no-AI population `L₀`. -/
theorem pressure_lt_no_ai_iff {d L L₀ η I C : ℝ}
    (hη : 0 ≤ η) (hi : 0 ≤ I) :
    pressure d L η I C < pressure d L₀ η 0 0 ↔
      d * (L - L₀) + C * (1 + η * I) < d * L₀ * η * I := by
  have hden : 0 < 1 + η * I := by positivity
  rw [pressure_no_ai, pressure, ← lt_sub_iff_add_lt, div_lt_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Once capability doubles the threshold, at least `9/16` of any lower bound
on relative capability contributes to effective autonomous innovation. -/
theorem autonomous_lower {T M A m : ℝ} (hT : 0 < T) (hM : 2 * T ≤ M)
    (_hA : 0 < A) (hm : 0 ≤ m) (hrel : m ≤ M / A) :
    9 / 16 * m ≤ autonomous T M A := by
  have hMpos : 0 < M := by linarith
  have hcross : T < M := by linarith
  have hr0 : 0 ≤ T / M := div_nonneg hT.le hMpos.le
  have hrhalf : T / M ≤ 1 / 2 := by
    apply (div_le_iff₀ hMpos).mpr
    linarith
  have hr2 : (T / M) ^ 2 ≤ 1 / 4 := by nlinarith
  have hactivation : (9 / 16 : ℝ) ≤ activation T M := by
    rw [activation, ite_eq_right (not_le_of_gt hcross)]
    nlinarith [sq_nonneg (1 - (T / M) ^ 2 - 3 / 4)]
  unfold autonomous
  calc
    9 / 16 * m ≤ activation T M * m := mul_le_mul_of_nonneg_right hactivation hm
    _ ≤ activation T M * (M / A) :=
      mul_le_mul_of_nonneg_left hrel (activation_nonneg T M)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
