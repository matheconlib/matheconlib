/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry and liquidity in procurement

A buyer procures one unit of each essential input separately. Fix all
rival bids. A supplier wins below its cutoff (the lesser of the reserve
and lowest rival bid), with fixed priority at equality. Losing pays zero.
See Vickrey (1961), Counterspeculation, Auctions, and Competitive Sealed
Tenders. Here the low bid wins.

For a covered input, x is the old winner's cost and p its critical price.
Entry at z leaves the old winner in place on a tie. All formulas use
truthful bids and distinct single-input suppliers. Liquidity is sized
before the realization and is not a rationing rule applied to reports.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Mechanism.ProcurementEntry
open Finset

/-- Quasilinear payoff against fixed rivals. -/
def utility (win : ℝ → Prop) (pay : ℝ → ℝ) (cost bid : ℝ) : ℝ := by
  classical
  exact if win bid then pay bid - cost else 0

/-- Truthful reporting is optimal and voluntary for each nonnegative type. -/
def Honest (win : ℝ → Prop) (pay : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 0 ≤ utility win pay x x ∧
    ∀ y : ℝ, 0 ≤ y → utility win pay x y ≤ utility win pay x x

/-- Either tie priority is permitted. -/
def Cutoff (win : ℝ → Prop) (p : ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → x < p → win x) ∧ (∀ x : ℝ, 0 ≤ x → win x → x ≤ p)

variable {p x z : ℝ} {win : ℝ → Prop}

/-- The critical price is forced even if the supplier loses ties.
The type and report domains contain all nonnegative reals. -/
theorem honest_iff (h : Cutoff win p) (pay : ℝ → ℝ) :
    Honest win pay ↔ ∀ x, 0 ≤ x → win x → pay x = p := by
  constructor
  · intro H t ht hw
    have ir := (H t ht).1
    simp only [utility, hw, ↓reduceIte] at ir
    apply le_antisymm
    · by_contra! hh
      let y := (p + pay t) / 2
      have hy : 0 ≤ y := by unfold y; linarith [h.2 t ht hw]
      have hn : ¬ win y := fun w ↦ by have := h.2 y hy w; unfold y at this; linarith
      have hi := (H y hy).2 t ht
      simp only [utility, hn, hw, ↓reduceIte] at hi
      unfold y at hi
      linarith
    · by_contra! hh
      let y := (pay t + p) / 2
      have hy : 0 ≤ y := by unfold y; linarith
      have hyw := h.1 y hy (by unfold y; linarith)
      have hi := (H t ht).2 y hy
      have hr := (H y hy).1
      simp only [utility, hw, hyw, ↓reduceIte] at hi hr
      unfold y at *
      linarith
  · intro H t ht
    have ir : 0 ≤ utility win pay t t := by
      by_cases hw : win t
      · simpa [utility, hw, H t ht hw] using h.2 t ht hw
      · simp [utility, hw]
    refine ⟨ir, fun y hy ↦ ?_⟩
    by_cases hw : win y
    · by_cases ht' : win t
      · simp [utility, hw, ht', H t ht ht', H y hy hw]
      · have he : p ≤ t := le_of_not_gt (fun hlt ↦ ht' (h.1 t ht hlt))
        simpa [utility, hw, ht', H y hy hw] using he
    · simpa [utility, hw] using ir

/-- New clearing payment. If the entrant wins it receives x. -/
def price (x p z : ℝ) : ℝ := min p (max x z)

/-- The incumbent faces the entrant and all earlier rivals. -/
theorem incumbent_truthful (p z : ℝ) :
    Honest (fun t ↦ t ≤ min p z) (fun _ ↦ min p z) :=
  (honest_iff (p := min p z) ⟨fun _ _ h ↦ h.le, fun _ _ h ↦ h⟩ _).mpr fun _ _ _ ↦ rfl

/-- The entrant faces the previous winning bid and loses a tie. -/
theorem entrant_truthful (x : ℝ) : Honest (fun t ↦ t < x) (fun _ ↦ x) :=
  (honest_iff (p := x) ⟨fun _ _ h ↦ h, fun _ _ h ↦ h.le⟩ _).mpr fun _ _ _ ↦ rfl

/-- Buyer savings equal lost incumbent rent. The entrant captures the
entire resource cost reduction. -/
theorem split_rent (hx : x ≤ p) (z : ℝ) :
    let old := utility (fun t ↦ t ≤ min p z) (fun _ ↦ min p z) x x
    let new := utility (fun t ↦ t < x) (fun _ ↦ x) z z
    (x - min x z = new) ∧
    (p - x - old = p - price x p z) ∧
    (old + new = price x p z - min x z) := by
  rcases lt_or_ge z x with h | h
  · simp [utility, price, min_eq_right (h.le.trans hx), min_eq_right h.le,
      max_eq_left h.le, min_eq_right hx, h, h.not_ge]
  · simp [utility, price, h.not_gt, hx, h]

/-- Total information rent falls exactly when payment savings exceed
physical cost savings. -/
theorem rent_falls_iff (x p z : ℝ) :
    price x p z - min x z < p - x ↔ x - min x z < p - price x p z := by
  constructor <;> intro h <;> linarith

theorem price_falls_iff (x p z : ℝ) :
    price x p z < p ↔ x < p ∧ z < p := by
  simp [price, min_lt_iff]

/-- For any truthful voluntary critical allocation, the two possible
winning transfers coincide with the updated second price. -/
theorem forced_price {inc ent : ℝ → ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hz : 0 ≤ z)
    (hi : Honest (fun t ↦ t ≤ min p z) inc) (he : Honest (fun t ↦ t < x) ent) :
    (if x ≤ z then inc x else ent z) = price x p z := by
  split
  · next h =>
    have hc : Cutoff (fun t ↦ t ≤ min p z) (min p z) :=
      ⟨fun _ _ h ↦ h.le, fun _ _ h ↦ h⟩
    rw [(honest_iff hc inc).mp hi x hx (le_min hxp h), price, max_eq_right h]
  · next h =>
    have hc : Cutoff (fun t ↦ t < x) x := ⟨fun _ _ h ↦ h, fun _ _ h ↦ h.le⟩
    rw [(honest_iff hc ent).mp he z hz (lt_of_not_ge h), price,
      max_eq_left (le_of_not_ge h), min_eq_right hxp]

variable {I W : Type*} [Fintype I] [Fintype W]

/-- Total supplier float at each realization. -/
def draw (p : W → I → ℝ) (w : W) : ℝ := ∑ i, p w i

/-- One entrant per input. Setting z equal to p leaves an input unchanged. -/
def after (x p z : W → I → ℝ) (w : W) (i : I) : ℝ := price (x w i) (p w i) (z w i)

/-- Weighted total for a finite law. No independence is required.
The identities apply to arbitrary nonnegative weights as well. -/
def mean (μ : W → ℝ) (p : W → I → ℝ) : ℝ := ∑ w, μ w * draw p w

omit [Fintype W] in
theorem draw_le (x p z : W → I → ℝ) (w : W) :
    draw (after x p z) w ≤ draw p w :=
  sum_le_sum fun _ _ ↦ min_le_left _ _

omit [Fintype W] in
theorem draw_lt_iff (x p z : W → I → ℝ) (w : W) :
    draw (after x p z) w < draw p w ↔ ∃ i, x w i < p w i ∧ z w i < p w i := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply sum_le_sum
    intro i _
    exact le_of_not_gt fun hi ↦
      let hu := (price_falls_iff _ _ _).mp hi
      (hn i hu.1).not_gt hu.2
  · rintro ⟨i, h⟩
    exact sum_lt_sum (fun _ _ ↦ min_le_left _ _)
      ⟨i, mem_univ _, (price_falls_iff _ _ _).mpr h⟩

theorem mean_le {μ : W → ℝ} (hμ : ∀ w, 0 ≤ μ w) (x p z : W → I → ℝ) :
    mean μ (after x p z) ≤ mean μ p :=
  sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (draw_le x p z w) (hμ w)

/-- Expected rent reduction splits into lower payments less efficiency gains. -/
theorem expected_rents (μ : W → ℝ) (x p z : W → I → ℝ) :
    mean μ (fun w i ↦ p w i - x w i) -
      mean μ (fun w i ↦ after x p z w i - min (x w i) (z w i)) =
    (mean μ p - mean μ (after x p z)) -
      (mean μ x - mean μ (fun w i ↦ min (x w i) (z w i))) := by
  simp only [mean, draw, sum_sub_distrib, mul_sub]
  ring

variable [Nonempty W]

/-- Least liquidity covering every listed state, including zero-weight states. -/
def peak (p : W → I → ℝ) : ℝ := univ.sup' univ_nonempty (draw p)

/-- Buyer charge at a fixed settlement cost and financing rate. -/
def charge (f r s : ℝ) := f + (1 + r) * s

/-- Sharp joint working capital and buyer valuation requirements. -/
theorem finance_iff (p : W → I → ℝ) {f r K v : ℝ} (hr : 0 ≤ r) :
    (∀ w, draw p w ≤ K ∧ charge f r (draw p w) ≤ v) ↔
      peak p ≤ K ∧ charge f r (peak p) ≤ v := by
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := exists_mem_eq_sup' univ_nonempty (draw p)
    rw [peak, hw]
    exact h w
  · rintro ⟨hk, hv⟩ w
    have hl : draw p w ≤ peak p := le_sup' _ (mem_univ w)
    refine ⟨hl.trans hk, ?_⟩
    unfold charge at hv ⊢
    linarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 + r)]

theorem peak_le (x p z : W → I → ℝ) : peak (after x p z) ≤ peak p :=
  sup'_le _ _ fun w hw ↦ (draw_le x p z w).trans (le_sup' (draw p) hw)

/-- A strict reduction requires savings at every old peak, even when
the identity of the worst state changes after entry. -/
theorem peak_lt_iff (x p z : W → I → ℝ) :
    peak (after x p z) < peak p ↔
    ∀ w, draw p w = peak p → ∃ i, x w i < p w i ∧ z w i < p w i := by
  constructor
  · intro h w hw
    rw [← draw_lt_iff, hw]
    exact lt_of_le_of_lt (le_sup' _ (mem_univ w)) h
  · intro h
    obtain ⟨w, _, hw⟩ := exists_mem_eq_sup' univ_nonempty (draw (after x p z))
    change peak (after x p z) = _ at hw
    rw [hw]
    have hu : draw p w ≤ peak p := le_sup' _ (mem_univ w)
    rcases hu.eq_or_lt with he | hl
    · exact ((draw_lt_iff x p z w).mpr (h w he)).trans_le hu
    · exact lt_of_le_of_lt (draw_le x p z w) hl

/-- The exact liquidity reduction is the smallest sum of original
headroom and realized savings over all states. -/
theorem peak_gap (x p z : W → I → ℝ) :
    peak p - peak (after x p z) = univ.inf' univ_nonempty fun w ↦
      (peak p - draw p w) + (draw p w - draw (after x p z) w) := by
  apply le_antisymm
  · apply le_inf'
    intro w hw
    have h : draw (after x p z) w ≤ peak (after x p z) := le_sup' _ hw
    linarith
  · obtain ⟨w, hw, he⟩ := exists_mem_eq_sup' univ_nonempty (draw (after x p z))
    apply le_trans (inf'_le _ hw)
    change peak (after x p z) = _ at he
    linarith

/-- Exact reduction of the minimum buyer valuation for full coverage. -/
theorem valuation_gap (x p z : W → I → ℝ) (f r : ℝ) :
    charge f r (peak p) - charge f r (peak (after x p z)) =
      (1 + r) * (peak p - peak (after x p z)) := by
  unfold charge
  ring

end MathEconLib.Mechanism.ProcurementEntry
end
