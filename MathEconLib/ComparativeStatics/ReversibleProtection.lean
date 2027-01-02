/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.StagedProtection

/-!
# The value of reversing preparations

A single premium buys the right to recover capital from abandoned work.
After the report, each unused preparation can be sold, redeployed or written
off. Only the first two options incur a cancellation penalty. Pooled credit
offsets new orders only. Orders and routing use the same information, even
when realized settlements vary within a report cell.

Amounts are present values. In applications use nonnegative terms and limit
recoveries to invested capital if speculative resale is to be excluded.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset ProtectionTiming

/-- Settlement terms for pre-report preparations. -/
structure ReversibleProtection (ι Ω R : Type*) where
  /-- Underlying irreversible investment problem. -/
  plan : StagedProtection ι Ω R
  /-- Cash proceeds from selling abandoned work. -/
  salvage : Ω → ι → R
  /-- Capital available to offset second-stage purchases. -/
  transfer : Ω → ι → R
  /-- Charge for releasing a preparation by either route. -/
  penalty : Ω → ι → R

namespace ReversibleProtection

variable {ι Ω R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  [DecidableEq S] (p : ReversibleProtection ι Ω R) (s : Ω → S) (d : ℕ)

/-- First sell, second redeploy. Projects in neither set are written off if unused. -/
abbrev Route (ι Ω : Type*) := Ω → Finset ι × Finset ι

/-- Allocate abandoned preparations once, with equal instructions for equal reports. -/
def routes (a : Finset ι) (x : Schedule ι Ω) : Finset (Route ι Ω) :=
  (Fintype.piFinset fun w =>
    let z := (a \ x.2 w).powerset
    (z ×ˢ z).filter fun y => Disjoint y.1 y.2).filter fun r =>
      ∀ u v, s u = s v → r u = r v

omit [Fintype ι] in
theorem writeOff_mem (a : Finset ι) (x : Schedule ι Ω) :
    (fun _ => (∅, ∅)) ∈ routes s a x := by
  simp [routes, Fintype.mem_piFinset]

omit [Fintype ι] in
theorem routes_nonempty (a : Finset ι) (x : Schedule ι Ω) :
    (routes s a x).Nonempty := ⟨_, writeOff_mem s a x⟩

variable [AddCommGroup R] [LinearOrder R] [Mul R] [Nonempty Ω]

/-- The best bill without a reversal contract, optimizing preparations too. -/
def sunk : R := univ.inf' univ_nonempty (p.plan.cost s d)

/-- Expenditure before any recovery, including the full sunk preparation bill. -/
def gross (a : Finset ι) (x : Schedule ι Ω) (w : Ω) : R :=
  (p.plan.afterPrep a).bill x w + ∑ i ∈ a, p.plan.fee i

/-- Net recovery. Unused transfer capacity has no cash value. -/
def credit (a : Finset ι) (x : Schedule ι Ω) (r : Route ι Ω) (w : Ω) : R :=
  let m := p.plan.afterPrep a
  let orders := ∑ i ∈ x.2 w \ x.1, m.discount w * m.quote w i
  (∑ i ∈ (r w).1, (p.salvage w i - p.penalty w i)) +
    (min (∑ i ∈ (r w).2, p.transfer w i) (max 0 orders) -
      ∑ i ∈ (r w).2, p.penalty w i)

/-- Least worst net bill before paying for the right. -/
def reversible : R :=
  univ.inf' univ_nonempty fun a =>
    ((p.plan.afterPrep a).policies s d).inf' ((p.plan.afterPrep a).policies_nonempty s d)
      fun x => (routes s a x).inf' (routes_nonempty s a x) fun r =>
        univ.sup' univ_nonempty fun w => p.gross a x w - p.credit a x r w

/-- Maximum upfront payment relative to the optimized sunk-cost alternative. -/
def premium : R := p.sunk s d - p.reversible s d

theorem reversible_le_iff (b : R) :
    p.reversible s d ≤ b ↔ ∃ a, ∃ x ∈ (p.plan.afterPrep a).policies s d,
      ∃ r ∈ routes s a x, ∀ w, p.gross a x w - p.credit a x r w ≤ b := by
  simp only [reversible, inf'_le_iff, mem_univ, true_and, sup'_le_iff, true_implies]

variable [AddLeftMono R]

theorem sunk_le_iff (b : R) :
    p.sunk s d ≤ b ↔ ∃ a, ∃ x ∈ (p.plan.afterPrep a).policies s d,
      ∀ w, p.gross a x w ≤ b := by
  simp only [sunk, inf'_le_iff, mem_univ, true_and, StagedProtection.cost,
    ← le_sub_iff_add_le, reportCost_le_iff, gross]

/-- No obligation to cancel. A planner can always keep the old optimum. -/
theorem premium_nonneg : 0 ≤ p.premium s d := by
  apply sub_nonneg.mpr
  obtain ⟨a, x, hx, h⟩ := (p.sunk_le_iff s d _).mp le_rfl
  refine (p.reversible_le_iff s d _).mpr ⟨a, x, hx, _, writeOff_mem s a x, fun w => ?_⟩
  simpa [credit] using h w

/-- A single policy and report-contingent route can fund the quoted fee exactly
up to the premium, including equality. -/
theorem fee_iff (f : R) :
    f ≤ p.premium s d ↔ ∃ a, ∃ x ∈ (p.plan.afterPrep a).policies s d,
      ∃ r ∈ routes s a x, ∀ w, p.gross a x w - p.credit a x r w + f ≤ p.sunk s d := by
  rw [premium, le_sub_comm, reversible_le_iff]
  simp only [le_sub_iff_add_le]

/-- Maximize the guaranteed recovery after charging each revision for its
excess expenditure over the irreversible optimum. A cheaper revision has
slack, so it need not generate any receipts to support a positive premium. -/
theorem premium_eq :
    p.premium s d = univ.sup' univ_nonempty fun a =>
      ((p.plan.afterPrep a).policies s d).sup' ((p.plan.afterPrep a).policies_nonempty s d)
        fun x => (routes s a x).sup' (routes_nonempty s a x) fun r =>
          univ.inf' univ_nonempty fun w =>
            p.credit a x r w - (p.gross a x w - p.sunk s d) := by
  apply eq_of_forall_le_iff
  intro f
  rw [fee_iff]
  simp only [le_sup'_iff, le_inf'_iff, mem_univ, true_and, true_implies]
  refine exists_congr fun a => exists_congr fun x => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => forall_congr' fun w => ?_
  rw [← le_sub_iff_add_le', sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm]

/-- Positive value requires covering every revision's excess over the
optimized irreversible benchmark with strictly more than that excess. -/
theorem positive_iff :
    0 < p.premium s d ↔ ∃ a, ∃ x ∈ (p.plan.afterPrep a).policies s d,
      ∃ r ∈ routes s a x, ∀ w, p.gross a x w - p.sunk s d < p.credit a x r w := by
  simp only [premium, sub_pos, reversible, inf'_lt_iff, mem_univ, true_and,
    sup'_lt_iff, true_implies]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => sub_lt_comm

/-- Recovery can reduce the optimized worst bill by at most a uniform bound
on feasible net receipts. Reoptimizing preparations does not break the bound. -/
theorem premium_le (k : R)
    (h : ∀ a, ∀ x ∈ (p.plan.afterPrep a).policies s d,
      ∀ r ∈ routes s a x, ∀ w, p.credit a x r w ≤ k) : p.premium s d ≤ k := by
  obtain ⟨a, x, hx, r, hr, hb⟩ := (p.reversible_le_iff s d _).mp le_rfl
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  refine (p.sunk_le_iff s d _).mpr ⟨a, x, hx, fun w => ?_⟩
  exact (sub_le_iff_le_add.mp (hb w)).trans (add_le_add_right (h a x hx r hr w) _)

omit [Fintype ι] [Nonempty Ω] in
/-- A price-only ceiling counts each abandoned project at most once,
even if both disposal routes are attractive. -/
theorem credit_le (a : Finset ι) (x : Schedule ι Ω) (r : Route ι Ω)
    (hr : r ∈ routes s a x) (w : Ω) :
    p.credit a x r w ≤ ∑ i ∈ a \ x.2 w,
      max 0 (max (p.salvage w i) (p.transfer w i) - p.penalty w i) := by
  let f := fun i => max 0 (max (p.salvage w i) (p.transfer w i) - p.penalty w i)
  have hw := Fintype.mem_piFinset.mp (mem_filter.mp hr).1 w
  obtain ⟨h, hd⟩ := mem_filter.mp hw
  obtain ⟨hl, ht⟩ := mem_product.mp h
  have hsub := union_subset (mem_powerset.mp hl) (mem_powerset.mp ht)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun _ _ _ => le_max_left _ _))
  rw [sum_union hd]
  apply add_le_add
  · exact sum_le_sum fun _ _ =>
      le_trans (sub_le_sub_right (le_max_left _ _) _) (le_max_right _ _)
  · refine le_trans (sub_le_sub_right (min_le_left _ _) _) ?_
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ =>
      le_trans (sub_le_sub_right (le_max_right _ _) _) (le_max_right _ _)

/-- If penalties consume both proceeds, even a free right creates no savings. -/
theorem premium_eq_zero (h : ∀ w i, max (p.salvage w i) (p.transfer w i) ≤ p.penalty w i) :
    p.premium s d = 0 := by
  refine le_antisymm (p.premium_le s d 0 ?_) (p.premium_nonneg s d)
  intro a x _ r hr w
  apply (p.credit_le s a x r hr w).trans
  exact sum_nonpos fun i _ => max_le le_rfl (sub_nonpos.mpr (h w i))

end ReversibleProtection
end MathEconLib.ComparativeStatics.IndustrialResilience
