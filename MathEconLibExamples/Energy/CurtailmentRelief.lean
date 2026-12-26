/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.FairnessFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Storage and transmission under a common curtailment ceiling

Charging and exports each displace one unit of required cuts in one period.
Charging cost is net of the discounted value of recoverable energy. Export
capacity is usable immediately, with no losses or separate export revenue.
The envelope is defined everywhere. Its dispatch interpretation requires
feasible residual cuts, as in realized below.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.CurtailmentRelief

open MathEconLibExamples FairnessFrontier

variable {I : Type*} [Fintype I] [Nonempty I] (a c : I → ℝ) (D t : ℝ)

/-- Savings relative to leaving all surplus D for generators to curtail. -/
def avoided (x : ℝ) : ℝ := cost a c D t - cost a c (D - x) t

/-- An active generator price after x units have been absorbed. -/
def priced (x : ℝ) (i : I) : Prop := cost a c (D - x) t = line a c (D - x) i t

/-- A tight lower envelope gives the exact avoided cost. -/
theorem envelope (x : ℝ) :
    IsLeast (Set.range fun i ↦ cost a c D t - line a c D i t + c i * x)
      (avoided a c D t x) := by
  constructor
  · obtain ⟨i, hi⟩ := active a c (D - x) t
    refine ⟨i, ?_⟩
    rw [avoided, hi]
    unfold line
    ring
  · rintro _ ⟨i, rfl⟩
    have h := lower a c (D - x) i t
    unfold avoided
    unfold line at *
    linarith

/-- Savings can actually be delivered, and no compliant plan saves more. -/
theorem realized {x r : ℝ} (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r) (ht : r ≤ t)
    (he : D - x = r * ∑ i, a i) :
    IsGreatest ((fun y ↦ cost a c D t - Dispatch.cost c y) ''
      Dispatch.feasible (fun i ↦ t * a i) (D - x)) (avoided a c D t x) := by
  constructor
  · obtain ⟨y, hy, hc⟩ := attained c ha hr ht
    exact ⟨y, he.symm ▸ hy, by simp only [avoided, he, hc]⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_left (bound c hy) _

variable {a c D t} {x y z k : ℝ} {i j : I}

theorem support (hi : priced a c D t x i) (y : ℝ) :
    avoided a c D t y - avoided a c D t x ≤ c i * (y - x) := by
  have h := lower a c (D - y) i t
  unfold priced at hi
  unfold avoided
  unfold line at hi h
  linarith

/-- Two marginal prices certify an optimal charge, allowing a kink or either endpoint. -/
theorem optimal_charge (hx : x ∈ Set.Icc 0 z)
    (hi : priced a c D t x i) (hj : priced a c D t x j)
    (hl : 0 < x → k ≤ c i) (hu : x < z → c j ≤ k) :
    IsMaxOn (fun u ↦ avoided a c D t u - k * u) (Set.Icc 0 z) x := by
  intro y hy
  change avoided a c D t y - k * y ≤ avoided a c D t x - k * x
  rcases lt_trichotomy y x with h | rfl | h
  · linarith [support hi y, mul_le_mul_of_nonpos_right (hl (hy.1.trans_lt h))
      (sub_nonpos.mpr h.le)]
  · exact le_rfl
  · linarith [support hj y, mul_le_mul_of_nonneg_right (hu (h.trans_le hy.2))
      (sub_nonneg.mpr h.le)]

/-- With optimal charges before and after expansion the difference in net
savings is exactly the largest affordable battery upgrade fee. -/
theorem battery_upgrade {old new fee : ℝ} (hx : x ∈ Set.Icc 0 old) (hy : y ∈ Set.Icc 0 new)
    (ho : IsMaxOn (fun u ↦ avoided a c D t u - k * u) (Set.Icc 0 old) x)
    (hn : IsMaxOn (fun u ↦ avoided a c D t u - k * u) (Set.Icc 0 new) y) :
    (∃ u ∈ Set.Icc 0 new, ∀ v ∈ Set.Icc 0 old,
      avoided a c D t v - k * v + fee ≤ avoided a c D t u - k * u) ↔
      fee ≤ avoided a c D t y - avoided a c D t x - k * (y - x) := by
  constructor
  · rintro ⟨u, hu, h⟩
    have h₁ : avoided a c D t u - k * u ≤ avoided a c D t y - k * y := hn hu
    linarith [h x hx]
  · intro h
    refine ⟨y, hy, fun v hv ↦ ?_⟩
    have h₁ : avoided a c D t v - k * v ≤ avoided a c D t x - k * x := ho hv
    linarith

/-- Extra capacity is worth weakly less after more surplus has already been absorbed. -/
theorem diminishing (a c : I → ℝ) (D t : ℝ) (h : x ≤ y) (hz : 0 ≤ z) :
    avoided a c D t (y + z) - avoided a c D t y ≤
      avoided a c D t (x + z) - avoided a c D t x := by
  obtain ⟨i, hi⟩ := active a c (D - (x + z)) t
  obtain ⟨j, hj⟩ := active a c (D - y) t
  change priced a c D t (x + z) i at hi
  change priced a c D t y j at hj
  rcases le_total (c j) (c i) with hc | hc
  · linarith [support hi x, support hj (y + z), mul_le_mul_of_nonneg_right hc hz]
  · linarith [support hi (y + z), support hj x,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]

/-- After x units of storage, a line of capacity z can cover its fixed charge
iff that charge is below every residual price bound. Full use is optimal
when curtailment costs are nonnegative and x + z is feasible. -/
theorem investment_iff (a c : I → ℝ) (D t x : ℝ) (hc : ∀ i, 0 ≤ c i) (hz : 0 ≤ z) :
    (∃ u ∈ Set.Icc 0 z, k ≤ avoided a c D t (x + u) - avoided a c D t x) ↔
      ∀ i, k ≤ cost a c (D - x) t - line a c (D - x) i t + c i * z := by
  have he (u : ℝ) : avoided a c D t (x + u) - avoided a c D t x =
      avoided a c (D - x) t u := by
    unfold avoided
    rw [← sub_sub]
    ring
  constructor
  · rintro ⟨u, hu, hk⟩ i
    rw [he] at hk
    exact hk.trans (((envelope a c (D - x) t u).2 ⟨i, rfl⟩).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hu.2 (hc i)) _))
  · intro h
    refine ⟨z, ⟨hz, le_rfl⟩, ?_⟩
    rw [he]
    obtain ⟨i, hi⟩ := (envelope a c (D - x) t z).1
    exact (h i).trans_eq hi

end MathEconLibExamples.CurtailmentRelief
