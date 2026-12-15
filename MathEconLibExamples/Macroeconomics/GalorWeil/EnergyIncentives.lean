/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When private project selection maximizes recovery probability

With an unclipped quadratic research choice, private surplus is half the
prize-weighted discovery probability. If success recovers and failure does not,
equal positive prizes align project rankings with recovery probabilities.
The comparison fixes each project's privately induced effort and deployment;
it is not a claim of socially optimal effort or full economic efficiency.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

theorem score_half_prize_chance {m : Market} {j : Project}
    (ha : Admissible m j) (h0 : 0 ≤ j.pass * prize m j)
    (h1 : j.pass * prize m j ≤ cost m j) :
    score m j = prize m j * chance m j / 2 := by
  have hk : 0 < cost m j := cost_pos ha
  have he : effort m j = j.pass * prize m j / cost m j := by
    have hl : j.pass * prize m j / cost m j ≤ 1 :=
      (div_le_iff₀ hk).mpr (by simpa using h1)
    unfold effort choose
    rw [min_eq_right hl, max_eq_right (div_nonneg h0 hk.le)]
  unfold score chance
  rw [he]
  unfold reward
  field_simp
  ring

theorem recoveryProbability_eq_chance {m : Market} {j : Project}
    (hs : Recovers (draw m j d true)) (hf : ¬ Recovers (draw m j d false)) :
    recoveryProbability m j = chance m j := by
  classical
  simp [recoveryProbability, hs, hf]

theorem wins_iff_weighted_recovery {m : Market} {menu : Project → Prop} {j : Project}
    (hj : menu j) (ha : ∀ l, menu l → Admissible m l)
    (hc : ∀ l, menu l → 0 ≤ l.pass * prize m l ∧ l.pass * prize m l ≤ cost m l)
    (hs : ∀ l, menu l → Recovers (draw m l d true))
    (hf : ∀ l, menu l → ¬ Recovers (draw m l d false)) :
    Wins m menu j ↔ ∀ l, menu l →
      prize m l * recoveryProbability m l ≤ prize m j * recoveryProbability m j := by
  have hv (l : Project) (hl : menu l) :
      score m l = prize m l * recoveryProbability m l / 2 := by
    rw [recoveryProbability_eq_chance (hs l hl) (hf l hl)]
    exact score_half_prize_chance (ha l hl) (hc l hl).1 (hc l hl).2
  rw [wins_iff hj ha]
  constructor
  · intro h l hl
    have hh := h l hl
    rw [hv l hl, hv j hj] at hh
    linarith
  · intro h l hl
    rw [hv l hl, hv j hj]
    linarith [h l hl]

theorem wins_iff_recovery {m : Market} {menu : Project → Prop} {j : Project} {V : ℝ}
    (hj : menu j) (ha : ∀ l, menu l → Admissible m l)
    (hc : ∀ l, menu l → 0 ≤ l.pass * prize m l ∧ l.pass * prize m l ≤ cost m l)
    (hs : ∀ l, menu l → Recovers (draw m l d true))
    (hf : ∀ l, menu l → ¬ Recovers (draw m l d false))
    (hV : 0 < V) (hprize : ∀ l, menu l → prize m l = V) :
    Wins m menu j ↔ ∀ l, menu l → recoveryProbability m l ≤ recoveryProbability m j := by
  rw [wins_iff_weighted_recovery hj ha hc hs hf]
  constructor
  · intro h l hl
    have hh := h l hl
    rw [hprize l hl, hprize j hj] at hh
    by_contra hn
    have hp := mul_pos hV (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith
  · intro h l hl
    rw [hprize l hl, hprize j hj]
    exact mul_le_mul_of_nonneg_left (h l hl) hV.le

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
