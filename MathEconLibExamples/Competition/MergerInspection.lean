/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SecondBestMerger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Investigation before merger screening

An investigation reveals a signal before regulatory terms are chosen.
Use unconditional masses in each cell, so contingent welfare adds directly.
Prices and welfare must use the same units. A separate ex ante budget funds
indivisible investigations. The subsidy cap in Finance applies per deal.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Inspection

variable {Ω : Type} [Fintype Ω] (C : Cell Ω) (F : Finance)

private theorem exists_value : ∃ v, IsGreatest (outcomes C F) v := by
  rcases solve C F with h | ⟨i, _, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

def value := (exists_value C F).choose

theorem attained : IsGreatest (outcomes C F) (value C F) :=
  (exists_value C F).choose_spec

theorem value_nonneg : 0 ≤ value C F := (attained C F).2 (Or.inl rfl)

variable {I : Type} {State : I → Type}

/-- The uninspected regulator faces all signal cells together. -/
def pool (D : ∀ i, Cell (State i)) : Cell (Σ i, State i) where
  joint s := (D s.1).joint s.2
  damage s := (D s.1).damage s.2
  mass s := (D s.1).mass s.2
  nonneg s := (D s.1).nonneg s.2

variable [Fintype I] [∀ i, Fintype (State i)] (D : ∀ i, Cell (State i))

def informed := ∑ i, value (D i) F

def feeLimit := informed F D - value (pool D) F

/-- The contingent benchmark is attained by an entire family of policies. -/
theorem contingent :
    IsGreatest {w | ∃ y : I → ℝ, (∀ i, y i ∈ outcomes (D i) F) ∧ w = ∑ i, y i}
      (informed F D) := by
  refine ⟨⟨fun i ↦ value (D i) F, fun i ↦ (attained (D i) F).1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_le_sum fun i _ ↦ (attained (D i) F).2 (hy i)

/-- A regulator can ignore the signal, even under ex post worker protection. -/
theorem fee_nonneg : 0 ≤ feeLimit F D := by
  apply sub_nonneg.mpr
  rcases (attained (pool D) F).1 with h | ⟨d, t, h, he⟩
  · rw [h]
    exact Finset.sum_nonneg fun i _ ↦ value_nonneg (D i) F
  · rw [he, score, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ ↦ (attained (D i) F).2 (Or.inr ⟨d, t, ?_, rfl⟩)
    exact ⟨h.1, h.2.1, fun s hs ↦ h.2.2 ⟨i, s⟩ hs⟩

/-- Exact willingness to pay, including equality at the upper endpoint. -/
theorem fee_iff (p : ℝ) :
    (∃ y : I → ℝ, (∀ i, y i ∈ outcomes (D i) F) ∧
      value (pool D) F ≤ (∑ i, y i) - p) ↔ p ≤ feeLimit F D := by
  unfold feeLimit
  constructor
  · rintro ⟨y, hy, hp⟩
    have h : (∑ i, y i) ≤ informed F D := (contingent F D).2 ⟨y, hy, rfl⟩
    linarith
  · intro h
    exact ⟨fun i ↦ value (D i) F, fun i ↦ (attained (D i) F).1,
      show value (pool D) F ≤ informed F D - p by linarith⟩

/-- No subsidy is available, with the same revenue target and curvature. -/
def cashless : Finance := { F with budget := 0, budget_nonneg := le_rfl }

theorem no_subsidy_le : value C (cashless F) ≤ value C F := by
  rcases (attained C (cashless F)).1 with h | ⟨d, t, h, he⟩
  · rw [h]
    exact value_nonneg C F
  · have ht : 0 ≤ t := by simpa [cashless] using h.2.1
    exact (attained C F).2 (Or.inr ⟨d, t, ⟨h.1, (neg_nonpos.mpr F.budget_nonneg).trans ht,
      h.2.2⟩, he⟩)

/-- Exact test for dispensing with subsidy finance after a signal.
Prohibition or a maximizing cutoff with a nonnegative levy must exist. -/
theorem no_subsidy_iff :
    value C (cashless F) = value C F ↔ value C F = 0 ∨
      ∃ i, 0 ≤ ceiling C (C.joint i) ∧ candidate C F (C.joint i) = value C F := by
  constructor
  · intro he
    rcases solve C (cashless F) with h | ⟨i, hv, hi⟩
    · exact Or.inl (he.symm.trans ((attained C _).unique h))
    · have hl : 0 ≤ ceiling C (C.joint i) := by simpa [viable, cashless] using hv
      exact Or.inr ⟨i, hl, (hi.unique (attained C _)).trans he⟩
  · intro h
    refine le_antisymm (no_subsidy_le C F) ?_
    rcases h with he | ⟨i, hl, he⟩
    · rw [he]
      exact value_nonneg C _
    · have hv : viable C (cashless F) (C.joint i) := by simpa [viable, cashless] using hl
      rw [← he]
      exact (attained C (cashless F)).2 (attainable C _ hv)

/-- A portfolio of signal-contingent policies needs no subsidy exactly
when each separate cell can attain its own optimum without one. -/
theorem informed_cashless_iff :
    informed (cashless F) D = informed F D ↔ ∀ i, value (D i) (cashless F) = value (D i) F := by
  constructor
  · intro he i
    refine le_antisymm (no_subsidy_le (D i) F) (le_of_not_gt fun h ↦ ?_)
    exact (Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ no_subsidy_le (D j) F)
      ⟨i, Finset.mem_univ i, h⟩).ne he
  · intro h
    exact Finset.sum_congr rfl fun i _ ↦ h i

omit [Fintype Ω] in
/-- Full resolution of a state, keeping its original probability mass. -/
def reveal (i : Ω) : Cell Unit where
  joint _ := C.joint i
  damage _ := C.damage i
  mass _ := C.mass i
  nonneg _ := C.nonneg i

omit [Fintype Ω] in
private theorem single_floor (i : Ω) :
    protection (reveal C i) (C.joint i) = max 0 (C.damage i) := by
  apply le_antisymm
  · exact (protection_iff _ _ _).mpr ⟨le_max_left _ _, fun _ _ ↦ le_max_right _ _⟩
  · obtain ⟨hn, hd⟩ := (protection_iff (reveal C i) (C.joint i) _).mp le_rfl
    exact max_le hn (hd () le_rfl)

omit [Fintype Ω] in
/-- A subsidy at full information can only help a deal with private
losses and positive worker gains. Otherwise it is weakly dominated by a ban. -/
theorem revealed_cashless (i : Ω) (h : 0 ≤ C.joint i ∨ 0 ≤ C.damage i) :
    value (reveal C i) (cashless F) = value (reveal C i) F := by
  apply (no_subsidy_iff _ _).mpr
  rcases solve (reveal C i) F with hb | ⟨j, _, hj⟩
  · exact Or.inl ((attained _ _).unique hb)
  have he : candidate (reveal C i) F (C.joint i) = value (reveal C i) F :=
    hj.unique (attained _ _)
  rcases le_or_gt 0 (ceiling (reveal C i) (C.joint i)) with hl | hl
  · exact Or.inr ⟨j, hl, he⟩
  have ht := (subsidy_iff (reveal C i) F (C.joint i)).mpr (sub_neg.mp hl)
  have hf : fiscal F (levy (reveal C i) F (C.joint i)) ≤ 0 := by
    unfold fiscal
    apply mul_nonpos_of_nonneg_of_nonpos F.cost_pos.le
    apply sub_nonpos.mpr
    exact pow_le_pow_left₀ F.peak_nonneg (by linarith) _
  rw [ceiling, single_floor] at hl
  have hd : C.joint i ≤ C.damage i := by
    rcases lt_max_iff.mp (sub_neg.mp hl) with ha | ha
    · rcases h with h | h <;> linarith
    · exact ha.le
  left
  apply le_antisymm _ (value_nonneg _ _)
  rw [← he, candidate, score]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  split
  · exact mul_nonpos_of_nonneg_of_nonpos (C.nonneg i)
      (show C.joint i - C.damage i + fiscal F (levy (reveal C i) F (C.joint i)) ≤ 0 by linarith)
  · exact le_rfl

end MathEconLibExamples.SupplierOwnership.SecondBest.Inspection
