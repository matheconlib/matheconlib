/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Public investment with a shared capital budget

A planner divides one unit of capital across divisible projects. Benefits per unit
are in common welfare units and add within a state. The state law π and spending
shares w are separate finite distributions. Using shares excludes borrowing and shorts.
The risk penalty belongs to the planner's objective. No market equilibrium is assumed.

The two hazard scenarios below are illustrative, with no empirical calibration.
-/

@[expose] public section

namespace MathEconLibExamples.InfrastructureBudget

open MathEconLib MathEconLib.Preferences MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
  (π : FinDist Ω) (γ : ℝ) (project : I → Ω → ℝ)

/-- A bound on every project's marginal advantage bounds the loss against every
other feasible budget, with a deduction for the risk of the change in benefits. -/
theorem regret_le (w v : FinDist I) (ε : ℝ)
    (h : ∀ i, marginal π γ (w.expect project) (project i) ≤
      marginal π γ (w.expect project) (w.expect project) + ε) :
    score π γ (v.expect project) - score π γ (w.expect project) ≤
      ε - γ / 2 * cov π (v.expect project - w.expect project)
        (v.expect project - w.expect project) := by
  let m := marginal π γ (w.expect project)
  have he : m (v.expect project) = v.expect (fun i ↦ m (project i)) := by
    simp only [FinDist.expect_eq_sum, map_sum, map_smul]
  have hv : m (v.expect project) ≤ m (w.expect project) + ε := by
    rw [he]
    exact (v.expect_mono _ (fun _ ↦ m (w.expect project) + ε) h).trans_eq (v.expect_const _)
  have ht := score_change π γ (w.expect project) (v.expect project - w.expect project) 1
  rw [one_smul, add_sub_cancel, map_sub, one_pow, one_mul, one_mul] at ht
  rw [ht]
  exact sub_le_sub (sub_le_iff_le_add'.mpr hv) le_rfl

/-- An allocation is optimal exactly when no single project has positive marginal
advantage over the current portfolio. All alternative splits are covered. -/
theorem budget_optimal_iff (hγ : 0 ≤ γ) (w : FinDist I) :
    w.expect project ∈ Choice.maximizers (Preference.ofUtility (score π γ))
      (Set.range fun v : FinDist I ↦ v.expect project) ↔
      ∀ i, marginal π γ (w.expect project) (project i) ≤
        marginal π γ (w.expect project) (w.expect project) := by
  classical
  constructor
  · intro hw i
    rw [← sub_nonpos, ← map_sub]
    apply marginal_nonpos π γ hγ hw
    intro t ht ht'
    refine ⟨FinDist.mixture ⟨t, ht, ht'⟩ (FinDist.pure i) w, ?_⟩
    dsimp only
    rw [FinDist.expect_mixture, FinDist.expect_pure]
    change t • project i + (1 - t) • w.expect project = _
    rw [sub_smul, one_smul, smul_sub, ← add_sub_assoc, ← add_sub_assoc,
      add_comm (t • project i)]
  · intro h
    refine (Choice.mem_maximizers_ofUtility _).2 ⟨⟨w, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hr := regret_le π γ project w v 0 (by simpa only [add_zero] using h)
    exact sub_nonpos.mp (hr.trans (sub_nonpos.mpr
      (mul_nonneg (div_nonneg hγ (by norm_num)) (variance_nonneg π _))))

/-- One unit spent on drought protection returns four in drought. Flood protection
returns two in flood. Benefits are zero in the opposite state. -/
def protection (share : ℝ) (drought : Bool) : ℝ :=
  if drought then 4 * share else 2 * (1 - share)

/-- With equal hazard probabilities and unit risk aversion, four ninths goes to
drought and five ninths to flood. The identity prices any deviation from the optimum. -/
theorem protection_gap (s : ℝ) :
    let prior := FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
      (FinDist.pure true) (FinDist.pure false)
    score prior 1 (protection (4 / 9)) - score prior 1 (protection s) =
      9 / 2 * (s - 4 / 9) ^ 2 := by
  dsimp only
  simp only [score, variance_eq]
  simp [mean, FinDist.expect_mixture, FinDist.expect_pure, protection, smul_eq_mul]
  ring

end MathEconLibExamples.InfrastructureBudget
