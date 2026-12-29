/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
import MathEconLib.Matching.Contracts.StableOrder

/-! # Contract persistence and strict moves in a stable-outcome chain -/

open MathEconLib.Matching

variable {B S X : Type*} {M : Market B S X} {hs : M.Substitutable}

-- No IRC or finiteness assumptions for the raw fixed-point statement.
example {A D E : M.FixedPointStates hs} (hAD : A ≤ D) (hDE : D ≤ E) :
    A.outcome ∩ E.outcome ⊆ D.outcome :=
  Market.FixedPointStates.outcome_inter_subset_of_le hAD hDE

variable (hc : M.Consistent)

example {A D : M.StableOutcomes hs hc} : A.outcome ⊆ D.outcome ↔ A = D :=
  Market.StableOutcomes.outcome_subset_iff hc

-- Along a strictly increasing sequence, one can charge each step to a distinct
-- departing contract. This gives an injection without enumerating the market.
example (f : ℕ → M.StableOutcomes hs hc) (hf : StrictMono f) :
    ∃ x : ℕ → X, Function.Injective x ∧ ∀ i, x i ∈ (f i).outcome := by
  have loss (i : ℕ) :=
    Market.StableOutcomes.exists_permanent_loss_of_lt hc (hf (Nat.lt_succ_self i))
  choose x hx hlost using loss
  have distinct {i j : ℕ} (h : i < j) : x i ≠ x j := by
    intro e
    exact hlost i (f j) (hf.monotone (Nat.succ_le_of_lt h)) (e.symm ▸ hx j)
  refine ⟨x, ?_, hx⟩
  intro i j e
  exact le_antisymm (le_of_not_gt fun h ↦ distinct h e.symm) (le_of_not_gt fun h ↦ distinct h e)
