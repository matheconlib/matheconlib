/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SupplierOwnership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worker compensation and corrective merger pricing

Compare a change in control to independent supplier ownership. The buyer
pays the supplier a signed price, the worker group a nonnegative remedy,
and the treasury a signed charge. These are fixed transfers with no real
resource costs or effects on marginal investment incentives. The treasury
is included in social welfare. Workers can withhold consent in the voluntary
benchmark. Participation is weak, so endpoints are feasible.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.MergerPolicy

variable (A D : Project)

/-- Signed worker loss relative to independence. -/
def harm (q : ℝ) := workers A D 0 - workers A D q

def remedy (q : ℝ) := max 0 (harm A D q)

def benefit (q f : ℝ) := welfare A D q f - welfare A D 0 0

/-- Change in combined firm receipts, net of worker payment d and tax t. -/
def room (q f d t : ℝ) :=
  buyerNet A D q f + supplierNet A D q - (buyerNet A D 0 0 + supplierNet A D 0) - d - t

def Protect (q d : ℝ) : Prop := 0 ≤ d ∧ workers A D 0 ≤ workers A D q + d

def Consent (q f d t p : ℝ) : Prop :=
  buyerNet A D 0 0 ≤ buyerNet A D q f - p - d - t ∧
    supplierNet A D 0 ≤ supplierNet A D q + p

def Voluntary (q f : ℝ) : Prop := ∃ d, Protect A D q d ∧ ∃ p, Consent A D q f d 0 p

theorem protect_iff (q d : ℝ) : Protect A D q d ↔ remedy A D q ≤ d := by
  unfold Protect remedy harm
  rw [max_le_iff]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

theorem least_remedy (q : ℝ) : IsLeast {d | Protect A D q d} (remedy A D q) :=
  ⟨(protect_iff A D q _).mpr le_rfl, fun d h ↦ (protect_iff A D q d).mp h⟩

/-- Fixed charges shrink the interval of mutually acceptable prices. -/
theorem price_iff (q f d t p : ℝ) :
    Consent A D q f d t p ↔ p ∈ Set.Icc (supplierNet A D 0 - supplierNet A D q)
      (buyerNet A D q f - buyerNet A D 0 0 - d - t) := by
  rw [Set.mem_Icc]
  unfold Consent
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem consent_iff (q f d t : ℝ) :
    (∃ p, Consent A D q f d t p) ↔ 0 ≤ room A D q f d t := by
  unfold room
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hl, hu⟩ := (price_iff A D q f d t p).mp hp
    linarith
  · intro h
    exact ⟨_, (price_iff A D q f d t _).mpr ⟨le_rfl, by linarith⟩⟩

theorem accounting (q f d t : ℝ) :
    room A D q f d t = benefit A D q f + harm A D q - d - t := by
  unfold room benefit harm
  linarith [accounts A D q f 0, accounts A D 0 0 0]

/-- Complete interval of firm-funded remedies, including both endpoints. -/
theorem compensation_iff (q f d : ℝ) :
    (Protect A D q d ∧ ∃ p, Consent A D q f d 0 p) ↔
      d ∈ Set.Icc (remedy A D q) (benefit A D q f + harm A D q) := by
  rw [Set.mem_Icc, protect_iff, consent_iff, accounting]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- The part of the worker gain that firms cannot collect with one-way payments. -/
def upside (q : ℝ) := max 0 (-harm A D q)

theorem voluntary_score (q f : ℝ) :
    room A D q f (remedy A D q) 0 = benefit A D q f - upside A D q := by
  rw [accounting]
  unfold remedy upside
  rcases le_total 0 (harm A D q) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    linarith
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    linarith

/-- Voluntary protection excludes every harmful change. It can exclude
a beneficial one if workers gain more than the total surplus increase. -/
theorem voluntary_iff (q f : ℝ) : Voluntary A D q f ↔ upside A D q ≤ benefit A D q f := by
  have he : Voluntary A D q f ↔ 0 ≤ room A D q f (remedy A D q) 0 := by
    constructor
    · rintro ⟨d, hd, hp⟩
      have hl := (protect_iff A D q d).mp hd
      have hu := (consent_iff A D q f d 0).mp hp
      unfold room at hu ⊢
      linarith
    · exact fun h ↦ ⟨_, (least_remedy A D q).1, (consent_iff A D q f _ 0).mpr h⟩
  rw [he, voluntary_score, sub_nonneg]

theorem voluntary_when_harmed {q : ℝ} (h : workers A D q ≤ workers A D 0) (f : ℝ) :
    Voluntary A D q f ↔ welfare A D 0 0 ≤ welfare A D q f := by
  have hn : 0 ≤ harm A D q := sub_nonneg.mpr h
  rw [voluntary_iff, upside, max_eq_left (neg_nonpos.mpr hn), benefit, sub_nonneg]

/-- Tax net of compensation already paid. Negative values are subsidies. -/
def charge (q d : ℝ) := harm A D q - d

theorem corrected (q f d : ℝ) :
    room A D q f d (charge A D q d) = benefit A D q f := by
  rw [accounting, charge]
  ring

theorem corrected_consent (q f d : ℝ) :
    (∃ p, Consent A D q f d (charge A D q d) p) ↔
      welfare A D 0 0 ≤ welfare A D q f := by
  rw [consent_iff, corrected, benefit, sub_nonneg]

/-- Exact implementation at every additional fixed hurdle h determines
the charge uniquely. A single yes/no decision need not determine it. -/
theorem unique_charge (q f d t : ℝ) :
    (∀ h : ℝ, h ≤ room A D q f d t ↔ h ≤ benefit A D q f) ↔ t = charge A D q d := by
  constructor
  · intro h
    have he := le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    rw [accounting] at he
    unfold charge
    linarith
  · rintro rfl h
    rw [corrected]

end MathEconLibExamples.SupplierOwnership.MergerPolicy
