/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.MinimaxCompact
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# A minimax value on the unit interval

Both players choose a point of the unit interval. Player 0 receives `(2x - 1)(2y - 1)` when
player 0 chooses `x` and player 1 chooses `y`, and player 1 receives the negative. Player 0 gains
when both choices fall on the same side of `1 / 2`, and player 1 gains when they fall on opposite
sides.

If either player puts all mass on `1 / 2`, the factor for that player vanishes almost surely, so
player 0's expected payoff is zero whatever the other player does. The profile in which both
players choose `1 / 2` is therefore a saddle point of player 0's expected payoff, and the
saddle-point value lemmas of `MathEconLib.GameTheory.Strategic.Mixed.MinimaxCompact` show that
player 0's security level and player 1's ceiling are both zero.

## Main statements

* `intervalGame_mixedExtension_payoff_eq_zero`: Player 0's expected payoff is zero whenever some
  player puts all mass on `1 / 2`.
* `centerProfile_isSaddlePoint`: Both players choosing `1 / 2` is a saddle point of player 0's
  expected payoff.
* `intervalGame_minimax_value`: Player 0's security level and player 1's ceiling are zero.

## Tags

minimax theorem, zero-sum games, mixed strategies, saddle points, compact action spaces
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MeasureTheory

namespace MathEconLibExamples.GameTheory.IntervalMinimax

/-- Player 0's payoff `(2x - 1)(2y - 1)` from the choices `x` and `y`. -/
def centeredProduct (x y : unitInterval) : ℝ :=
  (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1)

/-- The zero-sum game on the unit interval in which player 0 receives `centeredProduct` and
player 1 receives its negative. -/
def intervalGame : StrategicGame (Fin 2) (fun _ ↦ unitInterval) ℝ where
  payoff i a := if i = 0 then centeredProduct (a 0) (a 1) else -centeredProduct (a 0) (a 1)

/-- The midpoint `1 / 2` of the unit interval. -/
def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Both players put all mass on `1 / 2`. -/
def centerProfile : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval) :=
  fun _ ↦ diracProba half

/-- Player 0's payoff is bounded by `1`. -/
lemma norm_intervalGame_payoff_zero_le (a : Fin 2 → unitInterval) :
    ‖intervalGame.payoff 0 a‖ ≤ 1 := by
  have hbound (x : unitInterval) : |2 * (x : ℝ) - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [unitInterval.nonneg x], by linarith [unitInterval.le_one x]⟩
  simp only [intervalGame, ↓reduceIte, centeredProduct, Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul (hbound (a 0)) (hbound (a 1)) (abs_nonneg _) zero_le_one

/-- Player 0's expected payoff is zero whenever some player puts all mass on `1 / 2`. -/
theorem intervalGame_mixedExtension_payoff_eq_zero
    (σ : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval)) (i : Fin 2)
    (hσ : σ i = diracProba half) :
    intervalGame.mixedExtension.payoff 0 σ = 0 := by
  have hae : ∀ᵐ a ∂Measure.pi (fun j ↦ (σ j : Measure unitInterval)), a i = half := by
    refine (Measure.quasiMeasurePreserving_eval (fun j ↦ (σ j : Measure unitInterval)) i).ae
      (p := fun y ↦ y = half) ?_
    rw [hσ]
    exact (ae_dirac_iff (measurableSet_singleton half)).2 rfl
  change ∫ a, intervalGame.payoff 0 a ∂Measure.pi (fun j ↦ (σ j : Measure unitInterval)) = 0
  rw [integral_congr_ae (g := fun _ ↦ 0) ?_, integral_zero]
  filter_upwards [hae] with a ha
  fin_cases i <;> simp_all [intervalGame, centeredProduct, half]

/-- Both players choosing `1 / 2` is a saddle point of player 0's expected payoff: every unilateral
deviation leaves the other player at `1 / 2`, so every payoff involved is zero. -/
theorem centerProfile_isSaddlePoint :
    (∀ τ : ProbabilityMeasure unitInterval,
        intervalGame.mixedExtension.payoff 0 (Function.update centerProfile 0 τ) ≤
          intervalGame.mixedExtension.payoff 0 centerProfile) ∧
      ∀ τ : ProbabilityMeasure unitInterval,
        intervalGame.mixedExtension.payoff 0 centerProfile ≤
          intervalGame.mixedExtension.payoff 0 (Function.update centerProfile 1 τ) := by
  have hcenter := intervalGame_mixedExtension_payoff_eq_zero centerProfile 0 rfl
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [hcenter, intervalGame_mixedExtension_payoff_eq_zero _ 1 (by simp [centerProfile])]
  · rw [hcenter, intervalGame_mixedExtension_payoff_eq_zero _ 0 (by simp [centerProfile])]

/-- Player 0's payoff is continuous. -/
lemma continuous_intervalGame_payoff_zero : Continuous (intervalGame.payoff 0) := by
  simp only [intervalGame, ↓reduceIte, centeredProduct]
  fun_prop

/-- Player 0's security level and player 1's ceiling are both zero. -/
theorem intervalGame_minimax_value :
    (⨆ σ : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval),
        ⨅ τ : ProbabilityMeasure unitInterval,
          intervalGame.mixedExtension.payoff 0 (Function.update σ 1 τ)) = 0 ∧
      (⨅ σ : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval),
        ⨆ τ : ProbabilityMeasure unitInterval,
          intervalGame.mixedExtension.payoff 0 (Function.update σ 0 τ)) = 0 := by
  obtain ⟨h₀, h₁⟩ := centerProfile_isSaddlePoint
  have hbound : ∃ C, ∀ a, ‖intervalGame.payoff 0 a‖ ≤ C := ⟨1, norm_intervalGame_payoff_zero_le⟩
  have hcenter := intervalGame_mixedExtension_payoff_eq_zero centerProfile 0 rfl
  have hmeas := continuous_intervalGame_payoff_zero.measurable
  rw [intervalGame.iSup_iInf_mixedExtension_payoff_eq_of_saddlePoint hbound hmeas h₀ h₁,
    intervalGame.iInf_iSup_mixedExtension_payoff_eq_of_saddlePoint hbound hmeas h₀ h₁,
    hcenter]
  exact ⟨rfl, rfl⟩

end MathEconLibExamples.GameTheory.IntervalMinimax

end
