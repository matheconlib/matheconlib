/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SecondBestMerger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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

theorem exists_value : ∃ v, IsGreatest (outcomes C F) v := by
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

section Allocation

variable {J : Type} (s : Finset J) (p v : J → ℝ) (B : ℝ)

/-- Other inspections are indivisible and must share a single appropriation. -/
def affordable : Set (Finset J) := {T | T ⊆ s ∧ (∑ j ∈ T, p j) ≤ B}

def net (T : Finset J) := ∑ j ∈ T, (v j - p j)

theorem exists_best (hB : 0 ≤ B) :
    ∃ w, IsGreatest ((net p v) '' affordable s p B) w := by
  classical
  let A := s.powerset.filter fun T ↦ (∑ j ∈ T, p j) ≤ B
  have hn : A.Nonempty := ⟨∅, by simp [A, hB]⟩
  obtain ⟨T, hT, hm⟩ := A.exists_max_image (net p v) hn
  refine ⟨net p v T, ⟨T, ?_, rfl⟩, ?_⟩
  · simpa [A, affordable] using hT
  · rintro _ ⟨U, hU, rfl⟩
    exact hm U (by simpa [A, affordable] using hU)

/-- Maximum incremental welfare. Only nonnegative budgets are used. -/
def best := if h : 0 ≤ B then (exists_best s p v B h).choose else 0

theorem best_spec (hB : 0 ≤ B) :
    IsGreatest ((net p v) '' affordable s p B) (best s p v B) := by
  rw [best, dif_pos hB]
  exact (exists_best s p v B hB).choose_spec

theorem best_mono {b : ℝ} (hb : 0 ≤ b) (hle : b ≤ B) :
    best s p v b ≤ best s p v B := by
  obtain ⟨T, hT, he⟩ := (best_spec s p v b hb).1
  exact (best_spec s p v B (hb.trans hle)).2 ⟨T, ⟨hT.1, hT.2.trans hle⟩, he⟩

/-- Buying this investigation can match every allocation that omits it
exactly when its gain covers the invoice and displaced net welfare. -/
theorem buy_iff (hB : 0 ≤ B) (hp : ∀ j, 0 ≤ p j) (fee : ℝ) :
    (∃ T ∈ affordable s p (B - fee), ∀ U ∈ affordable s p B,
      net p v U ≤ feeLimit F D - fee + net p v T) ↔
    fee ≤ B ∧ fee + (best s p v B - best s p v (B - fee)) ≤ feeLimit F D := by
  constructor
  · rintro ⟨T, hT, h⟩
    have hr : 0 ≤ B - fee := (Finset.sum_nonneg (s := T) fun j _ ↦ hp j).trans hT.2
    have ht : net p v T ≤ best s p v (B - fee) :=
      (best_spec s p v _ hr).2 ⟨T, hT, rfl⟩
    obtain ⟨U, hU, he⟩ := (best_spec s p v B hB).1
    exact ⟨sub_nonneg.mp hr, by linarith [h U hU]⟩
  · rintro ⟨hle, h⟩
    obtain ⟨T, hT, he⟩ := (best_spec s p v _ (sub_nonneg.mpr hle)).1
    refine ⟨T, hT, fun U hU ↦ ?_⟩
    have hu : net p v U ≤ best s p v B := (best_spec s p v B hB).2 ⟨U, hU, rfl⟩
    linarith

variable [DecidableEq J] (E : J → ∀ i, Cell (State i))

/-- Total welfare when only the selected transactions are investigated. -/
def welfare (T : Finset J) :=
  ∑ j ∈ s, if j ∈ T then informed F (E j) - p j else value (pool (E j)) F

theorem welfare_eq (T : Finset J) (hT : T ⊆ s) :
    welfare F s p E T = (∑ j ∈ s, value (pool (E j)) F) +
      net p (fun j ↦ feeLimit F (E j)) T := by
  have he (j : J) :
      (if j ∈ T then informed F (E j) - p j else value (pool (E j)) F) =
        value (pool (E j)) F + (if j ∈ T then feeLimit F (E j) - p j else 0) := by
    split <;> simp [feeLimit] <;> ring
  unfold welfare net
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]

/-- The finite allocation problem attains the optimum in actual regulatory welfare. -/
theorem optimal_allocation (hB : 0 ≤ B) :
    IsGreatest ((welfare F s p E) '' affordable s p B)
      ((∑ j ∈ s, value (pool (E j)) F) + best s p (fun j ↦ feeLimit F (E j)) B) := by
  have h := best_spec s p (fun j ↦ feeLimit F (E j)) B hB
  obtain ⟨T, hT, he⟩ := h.1
  refine ⟨⟨T, hT, ?_⟩, ?_⟩
  · rw [welfare_eq F s p E T hT.1, he]
  · rintro _ ⟨U, hU, rfl⟩
    rw [welfare_eq F s p E U hU.1]
    exact add_le_add le_rfl (h.2 ⟨U, hU, rfl⟩)

end Allocation

/-- Pooled regulation needs subsidy finance here. Perfect inspection
does equally well with zero subsidy capacity and raises welfare by 3/8. -/
theorem pooled_example :
    let G : Finance := ⟨1, 0, 1, zero_le_one, le_rfl, zero_lt_one⟩
    value pooled G = 3/8 ∧ value pooled (cashless G) = 0 ∧
      informed G inspected = 3/4 ∧ informed (cashless G) inspected = 3/4 := by
  intro G
  have hv : viable pooled G 1 := by
    rw [viable, ceiling, (pooled_terms G).1]
    norm_num [G]
  have he : candidate pooled G 1 = 3/8 := by
    rw [pooled_score]
    norm_num [G]
  have hi (A : Finance) (h : A.peak = 0) : informed A inspected = 3/4 := by
    have ha := (attained _ _).unique (inspected_approve A (by rw [h]; norm_num))
    have hb := (attained _ _).unique (inspected_ban A)
    simp [informed, Fintype.sum_bool, ha, hb, h]
  refine ⟨(attained _ _).unique ?_, (attained _ _).unique
    ((pooled_ban_iff _).mpr (Or.inl (by norm_num [cashless]))), hi G rfl, hi _ rfl⟩
  exact ⟨he ▸ attainable pooled G hv, fun _ hy ↦
    (upper_iff pooled G _).mpr ⟨by norm_num, fun _ _ ↦ he.le⟩ _ hy⟩

/-- With private loss one and worker gain three, perfect information
still leaves a strictly positive value of subsidy capacity. -/
theorem worker_gain_example :
    let G : Finance := ⟨1, 0, 1, zero_le_one, le_rfl, zero_lt_one⟩
    let A : Cell Unit := ⟨fun _ ↦ -1, fun _ ↦ -3, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    value A G = 1 ∧ value A (cashless G) = 0 := by
  intro G A
  have hp : protection A (-1) = 0 := by
    apply le_antisymm
    · exact (protection_iff _ _ _).mpr ⟨le_rfl, fun _ _ ↦ by norm_num [A]⟩
    · exact ((protection_iff A (-1) _).mp le_rfl).1
  have hv : viable A G (-1) := by rw [viable, ceiling, hp]; norm_num [G]
  have he : candidate A G (-1) = 1 := by
    rw [candidate, levy, ceiling, hp]
    norm_num [score, fiscal, A, G, min_def]
  constructor
  · apply (attained _ _).unique
    exact ⟨he ▸ attainable A G hv, fun _ hy ↦
      (upper_iff A G _).mpr ⟨zero_le_one, fun _ _ ↦ he.le⟩ _ hy⟩
  · apply (attained _ _).unique
    apply (prohibition_iff _ _).mpr
    intro i h
    change viable A (cashless G) (-1) at h
    rw [viable, ceiling, hp] at h
    norm_num [cashless] at h

end MathEconLibExamples.SupplierOwnership.SecondBest.Inspection
