/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthFrontier
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthHouseholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A threshold for delivered solar power

The available flow must support enough industrial activity for the household
transition to reach replacement before it exceeds the renewable land budget.
The test holds the idea technology and the skill response fixed.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar

def thresholdActivity (P : Solar) (b r : ℝ) := 20 * b / (r * P.θ * P.η * P.a)
def thresholdSun (P : Solar) (b r : ℝ) := useAt 1 P.m P.a (P.thresholdActivity b r)

theorem activity_threshold {m a S x : ℝ} (hm : 0 ≤ m) (hS : 0 < S) (hx : 0 ≤ x) :
    x ≤ activity 1 m a S ↔ useAt 1 m a x ≤ S := by
  have hw := weight_pos a
  have heq : required 1 m a (weight a * x) = useAt 1 m a x := by
    unfold required useAt
    field_simp
    ring
  rw [← heq, ← service_standard_iff (by norm_num) hm hS (mul_nonneg hw.le hx),
    services, one_mul, mul_le_mul_iff_right₀ hw]

theorem Regular.sun_iff {P : Solar} (h : P.Regular) {r R₀ b : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 / 2 ≤ R₀) (hR1 : R₀ ≤ 1)
    (hb : 0 < b) (h0 : b * P.N₀ ≤ r / 4) :
    (∀ t, 0 < stockPath r R₀ (fun i => b * P.cohort i) t) ↔ P.thresholdSun b r ≤ P.S := by
  have hd := mul_pos (mul_pos (mul_pos hr h.skills) h.ideas) h.productivity
  have hx : 0 < P.thresholdActivity b r := div_pos (by positivity) hd
  rw [h.land_iff hr.le hr1 hR hR1 hb h0, thresholdSun,
    ← activity_threshold h.intensity.le h.sun hx.le, thresholdActivity, div_le_iff₀ hd]
  unfold Solar.exposure Solar.rate Solar.effort
  constructor <;> intro hi <;> linarith only [hi]

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar
end
