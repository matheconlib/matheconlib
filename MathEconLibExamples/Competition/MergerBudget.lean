/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerInspection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A shared merger appropriation

An inspection fee is paid for sure. For each deal, a reserve must cover the
largest public draw across its mutually exclusive signals. Separate deals
can all close, so their reserves add. Future tax receipts cannot be pledged.
Transfers cancel in welfare, leaving the fiscal distortion of SecondBestMerger
and the direct resource cost of inspection.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Shared

open Inspection

variable {Ω : Type} [Fintype Ω] (C : Cell Ω) (F : Finance)

/-- Pay workers from nonnegative private surplus first. -/
def workers (c : ℝ) := max 0 (protection C c - max 0 c)

/-- A negative private cutoff also requires a payment to the firms. -/
def firms (c : ℝ) := max 0 (-c)

def draw (c : ℝ) := workers C c + firms c

theorem draw_nonneg (c : ℝ) : 0 ≤ draw C c :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem draw_eq (c : ℝ) : draw C c = max 0 (protection C c - c) := by
  have hp := ((protection_iff C c _).mp le_rfl).1
  unfold draw workers firms
  rcases le_total 0 c with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, sub_zero, max_eq_right hp, max_eq_right (neg_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr (h.trans hp)), sub_eq_add_neg]

/-- No double counting. The two payments exhaust the negative part of
the optimal signed levy, even when the fiscal peak is strictly positive. -/
theorem levy_draw (c : ℝ) : max 0 (-levy C F c) = draw C c := by
  rw [draw_eq, levy, ceiling]
  rcases le_total F.peak (c - protection C c) with h | h
  · rw [min_eq_left h, max_eq_left (neg_nonpos.mpr F.peak_nonneg),
      max_eq_left (by linarith [F.peak_nonneg] : protection C c - c ≤ 0)]
  · rw [min_eq_right h, neg_sub]

theorem funding_iff (c : ℝ) :
    (∃ t, Allowed C F (c - t) t) ↔ workers C c + firms c ≤ F.budget := by
  rw [budget_iff, ← draw_eq]
  rfl

theorem viable_iff (c : ℝ) : viable C F c ↔ draw C c ≤ F.budget := by
  rw [draw_eq, max_le_iff, and_iff_right F.budget_nonneg, viable, ceiling]
  constructor <;> intro h <;> linarith

/-- Replace the old per-deal cap by a reserve assigned from the common pot. -/
def fund (b : ℝ) : Finance := { F with budget := max 0 b, budget_nonneg := le_max_left _ _ }

theorem value_le {a b : ℝ} (h : ∀ i, draw C (C.joint i) ≤ max 0 a →
    draw C (C.joint i) ≤ max 0 b) : value C (fund F a) ≤ value C (fund F b) := by
  apply (upper_iff C (fund F a) _).mpr _ _ (attained C _).1
  refine ⟨value_nonneg _ _, fun i hi ↦ ?_⟩
  have hv := (viable_iff C (fund F b) _).mpr (h i ((viable_iff C _ _).mp hi))
  exact (attained C (fund F b)).2 (attainable C _ hv)

variable {I : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
  (D : ∀ i, Cell (S i))

/-- Zero, every pooled cutoff cost, and every signal-specific cutoff cost. -/
def levels : Finset ℝ :=
  insert 0 ((Finset.univ.image fun x ↦ draw (pool D) ((pool D).joint x)) ∪
    (Finset.univ.image fun x : Σ i, S i ↦ draw (D x.1) ((D x.1).joint x.2)))

/-- Round a real reserve down to a breakpoint without losing either option.
For a signal family it suffices to cover the largest required draw. -/
theorem round_down (b : ℝ) (hb : 0 ≤ b) :
    ∃ a ∈ levels D, 0 ≤ a ∧ a ≤ b ∧
      value (pool D) (fund F b) ≤ value (pool D) (fund F a) ∧
      informed (fund F b) D ≤ informed (fund F a) D := by
  let A := (levels D).filter fun x ↦ x ≤ b
  have hz : (0 : ℝ) ∈ A := Finset.mem_filter.mpr ⟨by simp [levels], hb⟩
  have hn : A.Nonempty := ⟨0, hz⟩
  let a := A.max' hn
  have ha : 0 ≤ a := Finset.le_max' A 0 hz
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp (A.max'_mem hn)
  have step (x : ℝ) (hx : x ∈ levels D) (h : x ≤ max 0 b) : x ≤ max 0 a := by
    rw [max_eq_right hb] at h
    rw [max_eq_right ha]
    exact Finset.le_max' A x (Finset.mem_filter.mpr ⟨hx, h⟩)
  refine ⟨a, hm, ha, hl, value_le _ _ (fun i ↦ step _ ?_), ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · refine Finset.sum_le_sum fun i _ ↦ value_le (D i) F fun j ↦ step _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩))

end MathEconLibExamples.SupplierOwnership.SecondBest.Shared
