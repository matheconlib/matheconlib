/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerBudget
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adaptive financing after a joint merger signal

Choose an investigation design and pay its fee before observing the signal.
Both regimes can condition posted terms on that same public signal. Only
the pooled regime can reassign intervention reserves across transactions.
Every listed signal must be covered, including any with zero mass.
Use unconditional masses in the cells, with additive welfare across deals.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Adaptive

open Shared

variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]

def peak (f : S → ℝ) := Finset.univ.sup' Finset.univ_nonempty f

theorem le_peak (f : S → ℝ) (s : S) : f s ≤ peak f :=
  Finset.le_sup' f (Finset.mem_univ s)

theorem peak_at (f : S → ℝ) : ∃ s, peak f = f s := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ Finset.univ_nonempty f
  exact ⟨s, h⟩

variable (x : S → J → ℝ)

def dedicated := ∑ j, peak fun s ↦ x s j

def pooledNeed := peak fun s ↦ ∑ j, x s j

/-- The exact cost of locking cash into separate accounts. -/
theorem dedicated_iff (b : ℝ) :
    dedicated x ≤ b ↔ ∃ a : J → ℝ, (∀ s j, x s j ≤ a j) ∧ (∑ j, a j) ≤ b := by
  constructor
  · exact fun h ↦ ⟨fun j ↦ peak fun s ↦ x s j, fun s j ↦ le_peak _ s, h⟩
  · rintro ⟨a, ha, hb⟩
    refine le_trans (Finset.sum_le_sum ?_) hb
    intro j _
    obtain ⟨s, he⟩ := peak_at fun t ↦ x t j
    exact he.trans_le (ha s j)

theorem pooled_iff (b : ℝ) : pooledNeed x ≤ b ↔ ∀ s, (∑ j, x s j) ≤ b := by
  constructor
  · exact fun h s ↦ (le_peak (fun t ↦ ∑ j, x t j) s).trans h
  · intro h
    obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, x t j
    exact he.trans_le (h s)

theorem pooling_le : pooledNeed x ≤ dedicated x :=
  (pooled_iff x _).mpr fun s ↦ Finset.sum_le_sum fun j _ ↦ le_peak (fun t ↦ x t j) s

/-- No capital is released precisely when all deal peaks can coincide. -/
theorem common_peak_iff :
    pooledNeed x = dedicated x ↔ ∃ s, ∀ j, x s j = peak (fun t ↦ x t j) := by
  constructor
  · intro h
    obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, x t j
    refine ⟨s, fun j ↦ le_antisymm (le_peak _ _) (le_of_not_gt fun hl ↦ ?_)⟩
    have ht : (∑ k, x s k) < dedicated x :=
      Finset.sum_lt_sum (fun k _ ↦ le_peak (fun t ↦ x t k) s) ⟨j, Finset.mem_univ _, hl⟩
    exact ht.ne (he.symm.trans h)
  · rintro ⟨s, hs⟩
    refine le_antisymm (pooling_le x) ?_
    exact (Finset.sum_congr rfl (fun j _ ↦ (hs j).symm)).trans_le
      ((pooled_iff x _).mp le_rfl s)

theorem factor_bound (hx : ∀ s j, 0 ≤ x s j) :
    dedicated x ≤ Fintype.card J * pooledNeed x := by
  have h (j : J) : peak (fun s ↦ x s j) ≤ pooledNeed x := by
    obtain ⟨s, he⟩ := peak_at fun t ↦ x t j
    rw [he]
    exact (Finset.single_le_sum (f := x s) (fun k _ ↦ hx s k) (Finset.mem_univ j)).trans
      ((pooled_iff x _).mp le_rfl s)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j)

/-- Mutually exclusive unit draws attain the factor for every nonempty size. -/
theorem exclusive [DecidableEq S] :
    let u : S → S → ℝ := fun s j ↦ if s = j then 1 else 0
    dedicated u = Fintype.card S ∧ pooledNeed u = 1 := by
  intro u
  have hp (j : S) : peak (fun s ↦ u s j) = 1 := by
    obtain ⟨s, he⟩ := peak_at fun t ↦ u t j
    refine le_antisymm (he.trans_le ?_) ?_
    · unfold u
      split <;> norm_num
    · simpa [u] using (le_peak (fun t ↦ u t j) j)
  constructor
  · simp [dedicated, hp]
  · obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, u t j
    exact he.trans (by simp [u])

variable {Ω : Type} [Fintype Ω] (C : Cell Ω) (F : Finance)

/-- A finite action is either a ban or a cutoff at a private gain. -/
def cash : Option Ω → ℝ
  | none => 0
  | some i => draw C (C.joint i)

def gain : Option Ω → ℝ
  | none => 0
  | some i => candidate C F (C.joint i)

theorem cash_nonneg (i : Option Ω) : 0 ≤ cash C i := by
  cases i with
  | none => exact le_rfl
  | some i => exact draw_nonneg _ _

theorem implement_cash (i : Option Ω) :
    gain C F i ∈ outcomes C (fund F (cash C i)) := by
  cases i with
  | none => exact Or.inl rfl
  | some i =>
    exact attainable C (fund F (cash C (some i)))
      ((viable_iff _ _ (C.joint i)).mpr (le_max_right _ _))

/-- Arbitrary continuous terms can be replaced without extra cash or welfare loss. -/
theorem reduce_cell {b y : ℝ} (hb : 0 ≤ b) (hy : y ∈ outcomes C (fund F b)) :
    ∃ i, cash C i ≤ b ∧ y ≤ gain C F i := by
  rcases solve C (fund F b) with h | ⟨i, hv, hi⟩
  · exact ⟨none, hb, h.2 hy⟩
  · have hl : draw C (C.joint i) ≤ max 0 b := (viable_iff C _ _).mp hv
    rw [max_eq_right hb] at hl
    exact ⟨some i, hl, hi.2 hy⟩

end MathEconLibExamples.SupplierOwnership.SecondBest.Adaptive
