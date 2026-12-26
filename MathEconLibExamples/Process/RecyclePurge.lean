/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recycle or purge at fixed production

A single conserved material enters as fresh feed or recycled material.
Fixed production takes out `product`; a residual stream of size `tailMass`
splits into recycle and purge. A minimum purge is supplied externally.
There is no loss on return, no inventory change and no composition model.
All costs are linear per unit of mass in the same period.
-/

@[expose] public section

namespace MathEconLibExamples.RecyclePurge

open MathEconLib MathEconLib.Preferences

/-- Mass flows in one period. -/
structure Flow where
  fresh : ℝ
  recycle : ℝ
  purge : ℝ

/-- Process balance, splitter balance, nonnegativity, return capacity and purge floor. -/
def feasible (product tailMass cap floor : ℝ) : Set Flow :=
  {x | x.fresh + x.recycle = product + tailMass ∧ x.recycle + x.purge = tailMass ∧
    0 ≤ x.fresh ∧ 0 ≤ x.recycle ∧ x.recycle ≤ cap ∧ floor ≤ x.purge ∧ 0 ≤ x.purge}

/-- Operating expenditure at feed price, return cost and disposal fee. -/
noncomputable def cost (feed rate fee : ℝ) (x : Flow) : ℝ :=
  feed * x.fresh + rate * x.recycle + fee * x.purge

/-- Split the tail and supply exactly the missing fresh input. -/
noncomputable def plan (product tailMass r : ℝ) : Flow :=
  ⟨product + (tailMass - r), r, tailMass - r⟩

variable {product tailMass cap floor feed rate fee : ℝ} {x y : Flow}

/-- The internal recycle cancels in the plant boundary balance. -/
theorem external_balance (hx : x ∈ feasible product tailMass cap floor) :
    x.fresh = product + x.purge := by
  linarith [hx.1, hx.2.1]

/-- Exact projection of the balance equations onto recycled mass. -/
theorem feasible_iff (hp : 0 ≤ product) (hf : 0 ≤ floor) :
    x ∈ feasible product tailMass cap floor ↔
      x = plan product tailMass x.recycle ∧
      x.recycle ∈ Set.Icc 0 (min cap (tailMass - floor)) := by
  rcases x with ⟨f, r, w⟩
  simp only [feasible, Set.mem_ofPred_eq, plan, Flow.mk.injEq, Set.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨h, g, _, hr, hc, hw, _⟩
    exact ⟨⟨by linarith, trivial, by linarith⟩, hr, hc, by linarith⟩
  · rintro ⟨⟨h, _, g⟩, hr, hc, hw⟩
    exact ⟨by linarith, by linarith, by linarith, hr, hc, by linarith, by linarith⟩

/-- Each additional unit returned displaces both a purchase and a disposal. -/
theorem cost_gap (feed rate fee : ℝ) (hx : x ∈ feasible product tailMass cap floor)
    (hy : y ∈ feasible product tailMass cap floor) :
    cost feed rate fee y - cost feed rate fee x =
      (feed + fee - rate) * (x.recycle - y.recycle) := by
  have h (z : Flow) (hz : z ∈ feasible product tailMass cap floor) :
      z.purge = tailMass - z.recycle := by linarith [hz.2.1]
  rw [cost, cost, external_balance hx, external_balance hy, h x hx, h y hy]
  ring

/-- All minimizing flows, including the entire feasible interval at indifference.
The positive margin selects the maximum return and the negative margin selects zero. -/
theorem mem_maximizers_iff (hp : 0 ≤ product) (hf : 0 ≤ floor) :
    x ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost feed rate fee z)
      (feasible product tailMass cap floor) ↔
    x ∈ feasible product tailMass cap floor ∧
      (rate < feed + fee → x.recycle = min cap (tailMass - floor)) ∧
      (feed + fee < rate → x.recycle = 0) := by
  rw [Choice.mem_maximizers_ofUtility]
  let L := min cap (tailMass - floor)
  constructor
  · rintro ⟨hx, best⟩
    have h := ((feasible_iff hp hf).mp hx).2
    have test (r : ℝ) (hr : r ∈ Set.Icc 0 L) :
        0 ≤ (feed + fee - rate) * (x.recycle - r) := by
      have hy : plan product tailMass r ∈ feasible product tailMass cap floor :=
        (feasible_iff hp hf).mpr ⟨rfl, hr⟩
      rw [← show (plan product tailMass r).recycle = r from rfl,
        ← cost_gap feed rate fee hx hy]
      exact sub_nonneg.mpr (neg_le_neg_iff.mp (best hy))
    have hl : 0 ≤ L := h.1.trans h.2
    refine ⟨hx, fun ht ↦ le_antisymm h.2 ?_, fun ht ↦ le_antisymm ?_ h.1⟩
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (test L ⟨hl, le_rfl⟩) (sub_pos.mpr ht))
    · by_contra! he
      exact (test 0 ⟨le_rfl, hl⟩).not_gt
        (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr he))
  · rintro ⟨hx, hmax, hzero⟩
    refine ⟨hx, fun y hy ↦ neg_le_neg (sub_nonneg.mp ?_)⟩
    rw [cost_gap feed rate fee hx hy]
    have h := ((feasible_iff hp hf).mp hy).2
    rcases lt_trichotomy rate (feed + fee) with ht | ht | ht
    · rw [hmax ht]
      exact mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h.2)
    · rw [ht, sub_self, zero_mul]
    · rw [hzero ht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.le) (sub_nonpos.mpr h.1)

/-- A minimizing plan exists exactly when capacity is nonnegative and the residual
stream can cover the required purge. This also handles zero throughput. -/
theorem exists_optimal_iff (hp : 0 ≤ product) (hf : 0 ≤ floor) :
    (Choice.maximizers (Preference.ofUtility fun z ↦ -cost feed rate fee z)
      (feasible product tailMass cap floor)).Nonempty ↔ 0 ≤ cap ∧ floor ≤ tailMass := by
  constructor
  · rintro ⟨x, hx⟩
    have h := ((feasible_iff hp hf).mp ((mem_maximizers_iff hp hf).mp hx).1).2
    have k := le_min_iff.mp (h.1.trans h.2)
    exact ⟨k.1, sub_nonneg.mp k.2⟩
  · rintro ⟨hc, ht⟩
    have hl := le_min hc (sub_nonneg.mpr ht)
    rcases le_total rate (feed + fee) with h | h
    · refine ⟨plan product tailMass (min cap (tailMass - floor)), ?_⟩
      exact (mem_maximizers_iff hp hf).mpr
        ⟨(feasible_iff hp hf).mpr ⟨rfl, hl, le_rfl⟩, fun _ ↦ rfl, fun k ↦ (h.not_gt k).elim⟩
    · refine ⟨plan product tailMass 0, ?_⟩
      exact (mem_maximizers_iff hp hf).mpr
        ⟨(feasible_iff hp hf).mpr ⟨rfl, le_rfl, hl⟩, fun k ↦ (h.not_gt k).elim, fun _ ↦ rfl⟩

/-- Return costs more than buying feed, but avoiding disposal reverses the decision. -/
example : (⟨8, 2, 1⟩ : Flow) ∈ Choice.maximizers
    (Preference.ofUtility fun z ↦ -cost 4 5 2 z) (feasible 7 3 5 1) := by
  rw [mem_maximizers_iff (by norm_num) (by norm_num)]
  norm_num [feasible, min_def]

end MathEconLibExamples.RecyclePurge
