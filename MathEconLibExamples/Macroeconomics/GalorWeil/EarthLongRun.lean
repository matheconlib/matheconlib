/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthPopulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Long-run challenge, schooling, fertility, and knowledge growth

Population convergence determines the endogenous skill challenge and hence
optimal schooling and fertility. When the challenge coefficient is θ times
the knowledge-growth coefficient ρ, the rate ρ N converges to 5/θ.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

theorem challenge_tendsto_five {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) :
    Filter.Tendsto (fun t => k * people k N₀ t) Filter.atTop (nhds 5) := by
  simpa only [mul_div_cancel₀ _ (ne_of_gt hk)] using (people_tendsto hk hN).const_mul k

theorem schooling_tendsto_half {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) :
    Filter.Tendsto (fun t => Return.E (k * people k N₀ t))
      Filter.atTop (nhds (1 / 2)) := by
  have hd := challenge_tendsto_five hk hN
  have hquot := (hd.sub_const 1).div (hd.add_const 3) (by norm_num : (5 : ℝ) + 3 ≠ 0)
  have hmax : Filter.Tendsto
      (fun t => max (0 : ℝ) ((k * people k N₀ t - 1) / (k * people k N₀ t + 3)))
      Filter.atTop (nhds (max (0 : ℝ) ((5 - 1) / (5 + 3)))) :=
    tendsto_const_nhds.max hquot
  norm_num [Return.E] at hmax ⊢
  exact hmax

theorem replacement_tendsto_one {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) :
    Filter.Tendsto (fun t => replacement (k * people k N₀ t))
      Filter.atTop (nhds 1) := by
  have he := schooling_tendsto_half hk hN
  have hquot : Filter.Tendsto
      (fun t => (3 / 2 : ℝ) / (1 + Return.E (k * people k N₀ t)))
      Filter.atTop (nhds ((3 / 2 : ℝ) / (1 + 1 / 2))) :=
    tendsto_const_nhds.div (he.const_add 1) (by norm_num)
  norm_num at hquot
  exact hquot

theorem knowledge_growth_tendsto {θ ρ N₀ : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hN : 0 < N₀) :
    Filter.Tendsto (fun t => ρ * people (θ * ρ) N₀ t)
      Filter.atTop (nhds (5 / θ)) := by
  have hlimit := (people_tendsto (mul_pos hθ hρ) hN).const_mul ρ
  have heq : ρ * (5 / (θ * ρ)) = 5 / θ := by
    field_simp [ne_of_gt hθ, ne_of_gt hρ]
  rw [heq] at hlimit
  exact hlimit

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
