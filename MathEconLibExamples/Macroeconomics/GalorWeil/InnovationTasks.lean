/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.AutonomousInnovation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Indispensable tasks and autonomous innovation

Equation (8) is the maximum requirement over a finite nonempty set of tasks.
Each task requirement is positive and fixed independently of technological
knowledge. Feasibility includes equality; operational innovation requires strict
crossing. Equation (9) has productivity `χ > 0` and elasticity `0 < θ ≤ 1`.
The activation in Section 2.2.4 uses real exponents `p > 0` and `q > 1`.
The sign results below hold without the upper elasticity bound. Smoothness,
calibration, and a full equilibrium are outside this module's scope.

## References

Oded Galor (2026), *The Third Great Transition: From Human-Bound to Autonomous
AI-Driven Innovation*, CESifo Working Paper 13163, equations (8)–(9) and
Section 2.2.4. <https://www.ifo.de/DocDL/cesifo1_wp13163.pdf>
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition

/-- Maximum indispensable-task requirement, equation (8). -/
def threshold {ι : Type*} (J : Finset ι) (hne : J.Nonempty) (s : ι → ℝ) : ℝ :=
  J.sup' hne s

/-- Every indispensable task can be performed by machine cognition. -/
def Feasible {ι : Type*} (J : Finset ι) (s : ι → ℝ) (M : ℝ) : Prop :=
  ∀ j ∈ J, s j ≤ M

theorem threshold_le_iff {ι : Type*} (J : Finset ι) (hne : J.Nonempty)
    (s : ι → ℝ) (M : ℝ) : threshold J hne s ≤ M ↔ Feasible J s M := by
  exact Finset.sup'_le_iff hne s

theorem threshold_pos {ι : Type*} {J : Finset ι} (hne : J.Nonempty)
    {s : ι → ℝ} (hs : ∀ j ∈ J, 0 < s j) : 0 < threshold J hne s := by
  obtain ⟨j, hj⟩ := hne
  exact (hs j hj).trans_le (Finset.le_sup' s hj)

/-- Section 2.2.4's operational share, with real rather than natural exponents. -/
def activation (p q T M : ℝ) : ℝ :=
  if M ≤ T then 0 else (1 - (T / M) ^ p) ^ q

/-- Equation (9)'s potential contribution; the source assumes `χ > 0`, `0 < θ ≤ 1`. -/
def potential (χ θ A M : ℝ) : ℝ := χ * (M / A) ^ θ

/-- Operational contribution: activation times potential autonomous innovation. -/
def effective (p q T χ θ A M : ℝ) : ℝ :=
  activation p q T M * (χ * (M / A) ^ θ)

theorem activation_eq_zero_of_le {p q T M : ℝ} (h : M ≤ T) :
    activation p q T M = 0 := by simp [activation, h]

theorem effective_eq_zero_of_le {p q T χ θ A M : ℝ} (h : M ≤ T) :
    effective p q T χ θ A M = 0 := by simp [effective, activation_eq_zero_of_le h]

/-- At the maximum task requirement every task is feasible but the flow is zero. -/
theorem feasible_at_threshold_zero {ι : Type*} (J : Finset ι) (hne : J.Nonempty)
    (s : ι → ℝ) (p q χ θ A : ℝ) :
    Feasible J s (threshold J hne s) ∧
      effective p q (threshold J hne s) χ θ A (threshold J hne s) = 0 := by
  exact ⟨(threshold_le_iff J hne s _).mp le_rfl, effective_eq_zero_of_le le_rfl⟩

theorem activation_pos_iff {p q T M : ℝ} (hp : 0 < p) (hT : 0 < T) :
    0 < activation p q T M ↔ T < M := by
  constructor
  · intro h
    by_contra hn
    rw [activation_eq_zero_of_le (le_of_not_gt hn)] at h
    exact lt_irrefl _ h
  · intro h
    have hM := hT.trans h
    have hr := Real.rpow_lt_one (div_pos hT hM).le ((div_lt_one hM).mpr h) hp
    simpa [activation, not_le_of_gt h] using Real.rpow_pos_of_pos (sub_pos.mpr hr) q

theorem activation_nonneg {p q T M : ℝ} (hp : 0 < p) (hT : 0 < T) :
    0 ≤ activation p q T M := by
  by_cases h : M ≤ T
  · rw [activation_eq_zero_of_le h]
  · exact ((activation_pos_iff hp hT).mpr (lt_of_not_ge h)).le

theorem activation_le_one {p q T M : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hT : 0 < T) : activation p q T M ≤ 1 := by
  by_cases h : M ≤ T
  · rw [activation_eq_zero_of_le h]
    norm_num
  · have hM : 0 < M := hT.trans (lt_of_not_ge h)
    have hr0 := (Real.rpow_pos_of_pos (div_pos hT hM) p).le
    have hr1 := Real.rpow_lt_one (div_pos hT hM).le
      ((div_lt_one hM).mpr (lt_of_not_ge h)) hp
    exact (show activation p q T M = (1 - (T / M) ^ p) ^ q by simp [activation, h]) ▸
      Real.rpow_le_one (by linarith) (by linarith) (by linarith)

theorem potential_pos {χ θ A M : ℝ} (hc : 0 < χ) (hA : 0 < A) (hM : 0 < M) :
    0 < potential χ θ A M :=
  mul_pos hc (Real.rpow_pos_of_pos (div_pos hM hA) θ)

-- The shared source-domain signature is retained for downstream model applications.
set_option linter.unusedVariables false in
theorem effective_nonneg {p q T χ θ A M : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hT : 0 < T) (hc : 0 < χ) (ht : 0 < θ) (hA : 0 < A) (hM : 0 < M) :
    0 ≤ effective p q T χ θ A M :=
  mul_nonneg (activation_nonneg hp hT) (potential_pos hc hA hM).le

set_option linter.unusedVariables false in
theorem effective_pos_iff {p q T χ θ A M : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hT : 0 < T) (hc : 0 < χ) (ht : 0 < θ) (hA : 0 < A) (hM : 0 < M) :
    0 < effective p q T χ θ A M ↔ T < M := by
  change 0 < activation p q T M * potential χ θ A M ↔ _
  rw [mul_pos_iff_of_pos_right (potential_pos hc hA hM), activation_pos_iff hp hT]

/-- The pre-existing environmental example is exactly the quadratic specialization. -/
theorem activation_two (T M : ℝ) : activation 2 2 T M = Ecology.activation T M := by
  simp only [activation, Ecology.activation, ← Real.rpow_natCast _ 2]
  norm_num

theorem effective_eq_autonomous (T A M : ℝ) :
    effective 2 2 T 1 1 A M = Ecology.autonomous T M A := by
  simp [effective, activation_two, Ecology.autonomous]

end MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition
end
