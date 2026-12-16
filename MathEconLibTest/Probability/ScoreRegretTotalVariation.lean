/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.ScoreRegretTotalVariation

/-!
# Controls for score regret → TV recovery

Positive: binary Brier equality (sharp), Pinsker on a binary pair,
discounted coupling bound at `η = 0` and monotonicity in `η`.
Boundary: identical distributions, zero regret and zero TV.
Falsifier: dimension constant cannot be improved in general — on `Fin 4`
the Brier constant is `4/4 = 1`, not binary's `2` (statement-level control:
the theorem's constant is `4 / card`, recorded here by evaluation).
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.ScoreRegretTotalVariation

/-- Boundary control: identical distributions have zero TV and zero regret. -/
example (p : FinDist (Fin 2)) :
    tvDist p p = 0 ∧ brierRegret p p = 0 := by
  constructor <;> simp [tvDist, brierRegret]

/-- Positive control: binary Brier sharpness is an equality for every pair. -/
theorem binary_brier_sharp_example (p q : FinDist (Fin 2)) :
    brierRegret p q = 2 * (tvDist p q) ^ 2 :=
  brierRegret_eq_two_mul_tvDist_sq_binary p q

/-- Positive control: Pinsker recovery on `Fin 4` with positive `q` —
constant `2`, independent of the four outcomes. -/
example (p q : FinDist (Fin 4)) (hq : ∀ a, 0 < q.pmf a) :
    tvDist p q ≤ Real.sqrt (logRegret p q / 2) :=
  tvDist_le_sqrt_logRegret_div_two p q hq

/-- Dimension control: Brier constant on `Fin 4` is `4/4 = 1`, half the
binary constant — dimension worsens Brier recovery, unlike Pinsker. -/
example (p q : FinDist (Fin 4)) :
    (1 : ℝ) * (tvDist p q) ^ 2 ≤ brierRegret p q := by
  have h := four_div_card_mul_tvDist_sq_le_brierRegret (α := Fin 4)
    (by simp) p q
  simpa using h

/-- Boundary control: zero mismatch, zero discounted loss bound. -/
example (γ : ℝ) : discountedValueLossBound 0 γ = 0 := by
  simp [discountedValueLossBound]

/-- Positive control: discounted loss bound is monotone in the mismatch. -/
example : discountedValueLossBound (1 / 4) (1 / 2) ≤
    discountedValueLossBound (1 / 2) (1 / 2) :=
  discountedValueLossBound_mono (by norm_num [Set.mem_Ico])
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)

/-- Falsifier control: the coupling bound is strictly below the crude
`η / (1-γ)^2` when `η, γ > 0` — the denominator improvement is real. -/
example : discountedValueLossBound (1 / 2) (1 / 2) <
    (1 / 2) / (1 - 1 / 2 : ℝ) ^ 2 := by
  unfold discountedValueLossBound
  norm_num

end MathEconLibTest.ScoreRegretTotalVariation
