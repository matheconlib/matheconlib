/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-best merger screening

Conditional on a public signal, the regulator posts one worker payment and
one signed charge. Firms know the state, can negotiate a signed price, and
trade at indifference. Worker protection and a hard public funding limit
hold in each participating state, even one with zero weight.

The charge is revenue when positive and a subsidy when negative. Fiscal
value captures avoided distortionary finance less quadratic collection
or financing costs. Transfers themselves cancel in total surplus.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest

open MergerPolicy

/-- One information cell. Masses can be unnormalized. -/
structure Cell (Ω : Type) where
  joint : Ω → ℝ
  damage : Ω → ℝ
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i

structure Finance where
  budget : ℝ
  peak : ℝ
  cost : ℝ
  budget_nonneg : 0 ≤ budget
  peak_nonneg : 0 ≤ peak
  cost_pos : 0 < cost

variable {Ω : Type} (C : Cell Ω) (F : Finance)

/-- Fiscal value is zero at zero charge. Its initial slope is twice
the cost coefficient times the revenue target. -/
def fiscal (t : ℝ) := F.cost * (F.peak ^ 2 - (F.peak - t) ^ 2)

/-- Recover the acceptance rule from the two participation constraints.
The price can depend on the state, but the policy cannot. -/
theorem ownership_consent (A D : Project) (q f d t : ℝ) :
    (∃ p, Consent A D q f d t p) ↔ d + t ≤ benefit A D q f + harm A D q := by
  rw [consent_iff, accounting]
  constructor <;> intro h <;> linarith

/-- Fixed terms, protection conditional on trade, and a per-deal subsidy cap. -/
def Allowed (d t : ℝ) : Prop :=
  0 ≤ d ∧ -F.budget ≤ t ∧ ∀ i, d + t ≤ C.joint i → C.damage i ≤ d

variable [Fintype Ω]

def score (c t : ℝ) :=
  ∑ i, if c ≤ C.joint i then C.mass i * (C.joint i - C.damage i + fiscal F t) else 0

/-- Prohibition has the same value as retaining independence. -/
def outcomes : Set ℝ :=
  {v | v = 0 ∨ ∃ d t, Allowed C F d t ∧ v = score C F (d + t) t}

/-- Largest worker loss among participating states, floored at zero.
The inserted zero also covers an empty cell. -/
def losses (c : ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image fun i ↦ if c ≤ C.joint i then C.damage i else 0)

def protection (c : ℝ) := (losses C c).max' ⟨0, by simp [losses]⟩

theorem protection_iff (c d : ℝ) :
    protection C c ≤ d ↔ 0 ≤ d ∧ ∀ i, c ≤ C.joint i → C.damage i ≤ d := by
  rw [protection, Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (by simp [losses]), fun i hi ↦ h _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, ite_eq_left hi⟩)
  · rintro ⟨hd, hm⟩ v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    split
    next h => exact hm i h
    next => exact hd

/-- Largest public charge consistent with cutoff c and worker protection. -/
def ceiling (c : ℝ) := c - protection C c

theorem terms_iff (c t : ℝ) :
    Allowed C F (c - t) t ↔ -F.budget ≤ t ∧ t ≤ ceiling C c := by
  unfold Allowed ceiling
  rw [sub_add_cancel]
  have he := protection_iff C c (c - t)
  constructor
  · rintro ⟨hd, hb, hw⟩
    exact ⟨hb, by linarith [he.mpr ⟨hd, hw⟩]⟩
  · rintro ⟨hb, ht⟩
    obtain ⟨hd, hw⟩ := he.mp (by linarith)
    exact ⟨hd, hb, hw⟩

/-- Exact public liquidity requirement for a fixed participation cutoff. -/
theorem budget_iff (c : ℝ) :
    (∃ t, Allowed C F (c - t) t) ↔ max 0 (protection C c - c) ≤ F.budget := by
  rw [max_le_iff, and_iff_right F.budget_nonneg]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hb, hu⟩ := (terms_iff C F c t).mp ht
    unfold ceiling at hu
    linarith
  · intro h
    exact ⟨-F.budget, (terms_iff C F _ _).mpr ⟨le_rfl, by unfold ceiling; linarith⟩⟩

def levy (c : ℝ) := min F.peak (ceiling C c)

def payment (c : ℝ) := c - levy C F c

def viable (c : ℝ) : Prop := -F.budget ≤ ceiling C c

theorem implement {c : ℝ} (h : viable C F c) : Allowed C F (payment C F c) (levy C F c) := by
  apply (terms_iff C F c _).mpr
  exact ⟨le_min (by linarith [F.budget_nonneg, F.peak_nonneg]) h, min_le_right _ _⟩

theorem subsidy_iff (c : ℝ) : levy C F c < 0 ↔ c < protection C c := by
  rw [levy, min_lt_iff, or_iff_right F.peak_nonneg.not_gt, ceiling, sub_neg]

theorem tax_iff (c : ℝ) : 0 < levy C F c ↔ 0 < F.peak ∧ protection C c < c := by
  rw [levy, lt_min_iff, ceiling, sub_pos]

/-- At a fixed cutoff the best fiscal instrument is the revenue target
clipped by the worker protection requirement. -/
theorem fiscal_best {c t : ℝ} (ht : t ≤ ceiling C c) :
    fiscal F t ≤ fiscal F (levy C F c) := by
  unfold fiscal levy
  apply mul_le_mul_of_nonneg_left _ F.cost_pos.le
  apply sub_le_sub le_rfl
  rcases le_total F.peak (ceiling C c) with h | h
  · rw [min_eq_left h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [min_eq_right h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _

def candidate (c : ℝ) := score C F c (levy C F c)

theorem attainable {c : ℝ} (h : viable C F c) : candidate C F c ∈ outcomes C F := by
  refine Or.inr ⟨_, _, implement C F h, ?_⟩
  rw [payment, sub_add_cancel]
  rfl

end MathEconLibExamples.SupplierOwnership.SecondBest
