/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
import MathEconLib.Choice.RationalInattention

/-!
# Public rational-inattention interface

Use only the umbrella import. Check the distinction between a proposed marginal and
a proposed policy, the payoff guarantee, and the path from Shannon choice to the
common-cost characterization. No assumptions of full support or unique choice enter.
-/

open MathEconLib.Probability MathEconLib.Choice.RI

variable {Ω J T : Type*} [Fintype Ω] [Fintype J]
variable (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)

example : RationalizesShares μ u m ↔ ∀ j, score μ u m j ≤ 1 :=
  shares_iff μ u m

example (p : Ω → FinDist J) :
    Optimal μ u p ↔
      (∀ ω, 0 < μ.pmf ω → p ω = policy (μ.finMixture p) u ω) ∧
      Certified μ u (μ.finMixture p) :=
  optimal_iff μ u p

example (κ δ : ℝ) (hκ : 0 < κ) (h : ∀ j, score μ (scaled u κ) m j ≤ 1 + δ)
    (r : Ω → FinDist J) :
    payoff μ u κ r - payoff μ u κ (policy m (scaled u κ)) ≤ κ * δ :=
  payoff_error μ u κ hκ m δ h r

example [Finite T] [Nonempty T] [Nonempty J]
    (v : T → Ω → J → ℝ) (s : T → FinDist J)
    (h : ∀ t j, score μ (v t) (s t) j ≤ 1) :
    ∃ C : Revealed.ExperimentCost Ω,
      Revealed.ImplementsAll μ v (fun t ↦ policy (s t) (v t)) C := by
  apply (Revealed.caplin_dean μ v _).mpr
  exact optimal_nias_niac μ v _ fun t ↦ policy_optimal μ (v t) (s t) (h t)
