/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Fixed and contingent prices for a transferable quota lot

For a single lot the buyer pays a signed amount p and the seller receives p + s.
Ask and bid are the seller's opportunity cost and buyer's gain in the realized state.
Participation is required ex post in every state. Support s is constant across states.
A contingent price can use the realized state, whereas a fixed price must work even
when the highest ask and lowest bid arise in different states.

We use bounds of ranges so the extreme reservations need not be attained.
The results concern voluntary participation with observable states, without strategic reports.
-/

public section

namespace MathEconLib.Optimization.QuotaTrade

variable {Ω : Type*} {ask bid : Ω → ℝ} {a b d : ℝ}

/-- All fixed prices satisfying both participation constraints, including the endpoints. -/
theorem fixedPrice_iff (ha : IsLUB (Set.range ask) a) (hb : IsGLB (Set.range bid) b)
    (p s : ℝ) :
    (∀ w, ask w ≤ p + s ∧ p ≤ bid w) ↔ a - s ≤ p ∧ p ≤ b := by
  constructor
  · intro h
    exact ⟨sub_le_iff_le_add.mpr (ha.2 (by rintro _ ⟨w, rfl⟩; exact (h w).1)),
      hb.2 (by rintro _ ⟨w, rfl⟩; exact (h w).2)⟩
  · rintro ⟨hl, hu⟩ w
    exact ⟨(ha.1 ⟨w, rfl⟩).trans (sub_le_iff_le_add.mp hl), hu.trans (hb.1 ⟨w, rfl⟩)⟩

/-- The lowest bid itself implements the minimum nonnegative fixed-price support. -/
theorem least_fixedSupport (ha : IsLUB (Set.range ask) a) (hb : IsGLB (Set.range bid) b) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ p : ℝ, ∀ w, ask w ≤ p + s ∧ p ≤ bid w}
      (max 0 (a - b)) := by
  refine ⟨⟨le_max_left _ _, b, (fixedPrice_iff ha hb _ _).2
    ⟨sub_le_comm.mp (le_max_right 0 (a - b)), le_rfl⟩⟩, ?_⟩
  rintro s ⟨hs, p, hp⟩
  obtain ⟨hl, hu⟩ := (fixedPrice_iff ha hb p s).1 hp
  exact max_le hs (sub_le_comm.mp (hl.trans hu))

/-- With observable states the buyer can pay its bid state by state. -/
theorem contingentPrice_iff (hd : IsLUB (Set.range (fun w ↦ ask w - bid w)) d) (s : ℝ) :
    (∃ p : Ω → ℝ, ∀ w, ask w ≤ p w + s ∧ p w ≤ bid w) ↔ d ≤ s := by
  constructor
  · rintro ⟨p, hp⟩
    apply hd.2
    rintro _ ⟨w, rfl⟩
    exact sub_le_iff_le_add'.mpr ((hp w).1.trans (add_le_add (hp w).2 (le_refl s)))
  · intro h
    exact ⟨bid, fun w ↦ ⟨sub_le_iff_le_add'.mp ((hd.1 ⟨w, rfl⟩).trans h), le_rfl⟩⟩

/-- The worst within-state spread determines the minimum support with repricing. -/
theorem least_contingentSupport (hd : IsLUB (Set.range (fun w ↦ ask w - bid w)) d) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ p : Ω → ℝ, ∀ w, ask w ≤ p w + s ∧ p w ≤ bid w}
      (max 0 d) := by
  exact ⟨⟨le_max_left _ _, (contingentPrice_iff hd _).2 (le_max_right _ _)⟩,
    fun _ hs ↦ max_le hs.1 ((contingentPrice_iff hd _).1 hs.2)⟩

/-- Repricing weakly reduces the required subsidy, even with unattained reservations. -/
theorem contingentSupport_le_fixed (ha : IsLUB (Set.range ask) a)
    (hb : IsGLB (Set.range bid) b) (hd : IsLUB (Set.range (fun w ↦ ask w - bid w)) d) :
    max 0 d ≤ max 0 (a - b) := by
  obtain ⟨hs, p, hp⟩ := (least_fixedSupport ha hb).1
  exact (least_contingentSupport hd).2 ⟨hs, fun _ ↦ p, hp⟩

end MathEconLib.Optimization.QuotaTrade
