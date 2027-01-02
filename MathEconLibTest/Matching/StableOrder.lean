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

-- Two-sided bound suggested by Sven Benson. Only contracts observed along
-- the sequence are counted; neither aggregate demand nor a finite X is needed.
example {k : ℕ} (f : Fin (k + 1) → M.StableOutcomes hs hc) (hf : StrictMono f)
    (hU : (⋃ i, (f i).outcome).Finite) :
    k ≤ (⋃ i, (f i).outcome).ncard -
      max (f 0).outcome.ncard (f (Fin.last k)).outcome.ncard := by
  let U := ⋃ i, (f i).outcome
  have count (b : Fin (k + 1)) (x : Fin k → X) (hinj : Function.Injective x)
      (hx : ∀ i, x i ∈ U \ (f b).outcome) :
      k + (f b).outcome.ncard ≤ U.ncard := by
    have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) x (fun i _ ↦ hx i)
      hinj.injOn (hU.subset Set.sdiff_subset)
    rw [Set.ncard_univ, Nat.card_fin] at h
    exact (Nat.add_le_add_right h _).trans_eq
      (Set.ncard_sdiff_add_ncard_of_subset (Set.subset_iUnion (fun i ↦ (f i).outcome) b) hU)
  have step (i : Fin k) := hf (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have gain (i : Fin k) := Set.not_subset.mp
    (mt (Market.StableOutcomes.outcome_subset_iff hc).mp (step i).ne')
  choose y hy hprev using gain
  have earlier (i : Fin k) (j : Fin (k + 1)) (h : j ≤ i.castSucc) :
      y i ∉ (f j).outcome := fun e ↦ hprev i
    (Market.FixedPointStates.outcome_inter_subset_of_le (hf.monotone h) (step i).le ⟨e, hy i⟩)
  have first := count 0 y (by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (earlier j i.succ h (eq ▸ hy i)).elim
    · exact h
    · exact (earlier i j.succ h (eq.symm ▸ hy j)).elim)
    (fun i ↦ ⟨Set.mem_iUnion.mpr ⟨i.succ, hy i⟩, earlier i 0 (Fin.zero_le _)⟩)
  choose x hx hlost using fun i ↦ Market.StableOutcomes.exists_permanent_loss_of_lt hc (step i)
  have last := count (Fin.last k) x (by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (hlost i (f j.castSucc) (hf.monotone h) (eq.symm ▸ hx j)).elim
    · exact h
    · exact (hlost j (f i.castSucc) (hf.monotone h) (eq ▸ hx i)).elim)
    (fun i ↦ ⟨Set.mem_iUnion.mpr ⟨i.castSucc, hx i⟩,
      hlost i _ (hf.monotone (Fin.le_last _))⟩)
  change k ≤ U.ncard - _
  omega
