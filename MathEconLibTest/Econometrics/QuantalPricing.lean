/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.QuantalPricing
import Mathlib.Tactic.NormNum

/-!
# Clients of the finite pricing interface

Hold consumer primitives and marginal cost fixed. Compare pure pricing with
logit pricing, including a noise level outside the contraction guarantee.
The last two examples check exact supply recovery and the positive noise restriction.
-/

open MathEconLib.Examples.Econometrics.QuantalPricing
open MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

example : (market.bertrand (fun _ _ ↦ 1)).Equilibrium (fun _ ↦ false) ∧
    (market.bertrand (fun _ _ ↦ 1)).Equilibrium (fun _ ↦ true) :=
  ⟨two_bertrand false, two_bertrand true⟩

example (s : Bool → Bool) :
    (market.joint (fun _ _ ↦ 1)).Equilibrium s ↔ s = fun _ ↦ true :=
  joint_high_iff s

-- The strict contraction test is silent at equality. The analytic test is decisive.
example : ∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ 1 / 45)).Equilibrium p :=
  (market_unique_iff (by norm_num : (0 : ℝ) < 1 / 45)).mpr (Or.inl le_rfl)

-- A tangency creates a second equilibrium even without a sign change.
example {τ : ℝ} (ht : 0 < τ) (hl : τ < 1 / 45)
    (he : turning τ = highResponse τ (turning τ)) :
    ¬ ∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p := by
  rw [market_unique_iff ht, or_iff_right (not_le.mpr hl)]
  exact he.not_lt

example : ∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ 1 / 50)).Equilibrium p :=
  market_unique (by norm_num)

example : ∃ x y z : ℝ, x < y ∧ y < z ∧
    ∀ p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ 1 / 100)).Equilibrium p ↔
      p = duopolyProfile x x ∨ p = duopolyProfile y y ∨ p = duopolyProfile z z :=
  market_exactly_three

-- Whatever branch is selected, the expected difference in prices is zero.
example {τ : ℝ} (ht : 0 < τ) {p : Profile (fun _ : Bool ↦ Bool)}
    (h : (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p) :
    mean p (fun s ↦ (actionPrice (s false) : ℝ) - (actionPrice (s true) : ℝ)) = 0 :=
  reply_fixed_expected_gap_zero ht ((market_qre_iff ht p).mp h)

-- Rows are (change in quantity, change in log probability, change in revenue).
example (c τ : ℝ) :
    ((-1) * c + τ * 1 = 1 ∧ (-2) * c + τ * 3 = 4) ↔ c = 1 ∧ τ = 2 := by
  rw [scalar_two_row_iff (by norm_num : (-1 : ℝ) * 3 - (-2) * 1 ≠ 0)]
  norm_num

-- Full rank alone cannot guarantee that the implied temperature is positive.
example (c τ : ℝ) (ht : 0 < τ) :
    ¬ ((-1) * c + τ * 1 = 1 ∧ (-2) * c + τ * 3 = 1) := by
  rw [scalar_two_row_iff (by norm_num : (-1 : ℝ) * 3 - (-2) * 1 ≠ 0)]
  intro h
  have := h.2 ▸ ht
  norm_num at this
