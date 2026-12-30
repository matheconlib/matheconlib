/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
import MathEconLib.Matching.Contracts.StableOrder

/-! # Contract sets along increasing sequences of stable outcomes -/

open MathEconLib.Matching

variable {B S X : Type*} {M : Market B S X} {hs : M.Substitutable}

-- No IRC or finiteness assumptions for the raw fixed-point statement.
example {A D E : M.FixedPointStates hs} (hAD : A ≤ D) (hDE : D ≤ E) :
    A.outcome ∩ E.outcome ⊆ D.outcome :=
  Market.FixedPointStates.outcome_inter_subset_of_le hAD hDE

variable (hc : M.Consistent)

example {A D : M.StableOutcomes hs hc} : A.outcome ⊆ D.outcome ↔ A = D :=
  Market.StableOutcomes.outcome_subset_iff hc

-- For a sequence strictly increasing in the seller choice order, choose
-- `x i ∈ (f i).outcome` outside `(f (i + 1)).outcome`. For every `j > i`,
-- `x i ∉ (f j).outcome`, whereas `x j ∈ (f j).outcome`. Thus `x` is injective.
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
