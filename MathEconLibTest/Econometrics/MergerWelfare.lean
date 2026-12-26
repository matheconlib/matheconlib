/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.QuantalPricing
import Mathlib.Tactic.NormNum

/-!
# Comparing three pricing regimes in the same market

Start at noise 1 / 10. Common ownership alone hurts consumers. At h = 1 / 4 a
move to 1 / 30 more than offsets the harm. Separate firms with access to that
same improvement would deliver higher consumer surplus still.
-/

open MathEconLib.Examples.Econometrics.QuantalPricing
open MathEconLib.Examples.Econometrics.QuantalPricing.Merger
open Filter

example : ∃ p, Independent (1 / 4) (1 / 10) p := exists_independent _ (by norm_num)

example {p : Bool → Bool → ℝ} (hp : Independent (1 / 4) (1 / 10) p) :
    consumers (1 / 4) (1 / 10) < mean p (surplus (1 / 4)) ∧
    mean p (surplus (1 / 4)) < consumers (1 / 4) (1 / 30) ∧
    mean p (profit (1 / 4)) < average (policy (1 / 4) (1 / 30)) (profit (1 / 4)) := by
  refine ⟨ownership_loss (by norm_num) (by norm_num) hp, ?_⟩
  have h := simultaneous_gains (by norm_num) (by norm_num) (by norm_num) hp
  rw [show fraction (1 / 4) * (1 / 10) = 1 / 30 by norm_num [fraction]] at h
  exact h

example {q : Bool → Bool → ℝ} (hq : Independent (1 / 4) (1 / 30) q) :
    consumers (1 / 4) (1 / 30) < mean q (surplus (1 / 4)) :=
  ownership_loss (by norm_num) (by norm_num) hq

-- No amount of extra precision compensates for ownership at h = 4.
example {p : Bool → Bool → ℝ} (hp : Independent 4 (1 / 10) p)
    {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1 / 10) :
    consumers 4 τ < mean p (surplus 4) :=
  no_rescue (by norm_num) (by norm_num) (by norm_num) hp hτ ht

-- At the threshold precision is irrelevant to joint pricing.
example : policy (1 / 2) (1 / 10) = policy (1 / 2) (1 / 30) := policy_half _ _

-- The top two portfolios have equal profit and opposite surplus contrasts.
-- The lower tier determines a strict gain even though its mass tends to zero.
example : ∀ᶠ t : ℝ in atTop,
    2 < average (response t⁻¹ (fun a : Bool × Bool ↦ if a.1 then 1 else 0))
      (fun a ↦ if a.1 && a.2 then 1 else 3) := by
  rw [eventual_gain_iff]
  refine ⟨0, ?_, fun r hr ↦ ?_⟩
  · simp only [profitTierCoefficient, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  · simp only [profitTierCoefficient, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases h : (1 : ℝ) = r
    · subst r
      norm_num
    · norm_num [h, hr.ne]
