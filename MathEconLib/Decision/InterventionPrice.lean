/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.RateDistortion
public import MathEconLib.Probability.FinDist.StationaryResponse
import Mathlib.Tactic.Linarith

/-!
# Pricing an intervention that draws resources from another decision

Payoffs are additive and expressed per period. A resource draw reduces the
budget available to the other activity. Its old supporting price gives a
lower bound on the opportunity cost, even after the activity is reoptimized.
-/

public section
namespace MathEconLib.Decision

open Probability BudgetPrice

variable {S X : Type*} [Fintype S] {μ ν : FinDist S} {P Q : S → FinDist S}
  {r u : S → ℝ} {z : S → S → ℝ} {B draw fee p : ℝ}

/-- Screen an intervention against a direct fee plus displaced resource value.
The new allocation y can be any feasible replacement for x. -/
theorem intervention_le_of_price
    {cost reward : X → ℝ} {x y : X} (price : Supports cost reward B x p)
    (budget : cost y + draw ≤ B) (hd : 0 ≤ draw) (hf : 0 ≤ fee)
    (hν : FinDist.finMixture ν Q = ν)
    (hu : ∀ s, r s - μ.expect r = u s - (P s).expect u)
    (hz : ∀ s t, μ.pmf s * (P s).pmf t * z s t =
      ν.pmf s * ((Q s).pmf t - (P s).pmf t))
    (bound : (μ.expect fun s ↦ (P s).expect fun t ↦ z s t ^ 2) *
      (μ.expect fun s ↦ (P s).expect fun t ↦ (u t - (P s).expect u) ^ 2) ≤
        (fee + p * draw) ^ 2) :
    ν.expect r + reward y - fee ≤ μ.expect r + reward x := by
  have h := FinDist.stationaryReward_sub_fee_le hν hu hz
    (add_nonneg hf (mul_nonneg price.2.1 hd)) bound
  linarith [price.2.2 y, mul_le_mul_of_nonneg_left budget price.2.1]

/-- An intervention uses part of a finite information budget. The baseline
decision and its least price are chosen before seeing any proposed replacement
channel, fee, or intervention size. Both activities share units of payoff. -/
theorem information_intervention_screen
    {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
    (π : FinDist T) (pay : T → A → ℝ) (hB : 0 < B) :
    ∃ K p, Supports (Channel.information π) (Channel.average π pay) B K p ∧
      ∀ {S : Type*} [Fintype S] {μ ν : FinDist S} {P Q : S → FinDist S}
      {r u : S → ℝ} {z : S → S → ℝ},
      FinDist.finMixture ν Q = ν →
      (∀ s, r s - μ.expect r = u s - (P s).expect u) →
      (∀ s t, μ.pmf s * (P s).pmf t * z s t =
        ν.pmf s * ((Q s).pmf t - (P s).pmf t)) →
      ∀ (L : T → FinDist A) (d f : ℝ), Channel.information π L + d ≤ B → 0 ≤ d → 0 ≤ f →
      (μ.expect fun s ↦ (P s).expect fun t ↦ z s t ^ 2) *
        (μ.expect fun s ↦ (P s).expect fun t ↦ (u t - (P s).expect u) ^ 2) ≤
          (f + p * d) ^ 2 →
      ν.expect r + Channel.average π pay L - f ≤ μ.expect r + Channel.average π pay K := by
  obtain ⟨K, p, hp, _, _⟩ := Channel.least_information_price π pay hB
  refine ⟨K, p, hp, ?_⟩
  intro S _ μ ν P Q r u z hν hu hz L d f hb hd hf h
  exact intervention_le_of_price hp hb hd hf hν hu hz h

end MathEconLib.Decision
