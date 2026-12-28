/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdoptionInvestment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bargaining over AI adoption savings

The owner sinks the adoption cost before bargaining. A contract protects
a fraction q of gross operating savings for the owner. The worker group,
supplier and owner then maximize the symmetric Nash product of gains over
disagreement on the remaining transferable surplus. Investment is verifiable.

The product criterion follows Nash, *The Bargaining Problem* (1950).
The three-party example uses the unconstrained production model of
AdoptionInvestment. Organizational savings are excluded.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry.Substitution.Adoption.Bargaining

variable {a B c k q z G S u v w : ℝ}

/-- Residual gains in owner, worker, supplier order. -/
def Split (S u v w : ℝ) : Prop := 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = S

def Nash (S u v w : ℝ) : Prop :=
  Split S u v w ∧ ∀ x y t, Split S x y t → x * y * t ≤ u * v * w

private theorem gap (h : Split S u v w) :
    0 ≤ (S - 3 * w)^2 * (4 * S - 3 * w) ∧
    (S - 3 * w)^2 * (4 * S - 3 * w) ≤ 4 * S^3 - 108 * (u * v * w) := by
  obtain ⟨hu, hv, hw, rfl⟩ := h
  constructor
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · linarith [mul_nonneg hw (sq_nonneg (u - v))]

private theorem third (h : Split S u v w) (hm : S / 3 * (S / 3) * (S / 3) ≤ u * v * w) :
    w = S / 3 := by
  obtain ⟨_, hle⟩ := gap h
  obtain ⟨hu, hv, hw, he⟩ := h
  by_contra hn
  have hp : 0 < 4 * S - 3 * w := by
    by_contra! hl
    apply hn
    linarith
  have hpos := mul_pos (sq_pos_of_ne_zero (show S - 3 * w ≠ 0 by
    intro hz
    apply hn
    linarith)) hp
  linarith

/-- Unique product maximizer, including zero residual surplus. -/
theorem nash_iff (hS : 0 ≤ S) :
    Nash S u v w ↔ u = S / 3 ∧ v = S / 3 ∧ w = S / 3 := by
  have he : Split S (S / 3) (S / 3) (S / 3) :=
    ⟨by linarith, by linarith, by linarith, by ring⟩
  constructor
  · rintro ⟨h, hm⟩
    have hl := hm _ _ _ he
    have hw := third h hl
    obtain ⟨hu, hv, hn, hs⟩ := h
    have hh : Split S v w u := ⟨hv, hn, hu, by linarith⟩
    have hx := third hh (by linarith)
    exact ⟨hx, by linarith, hw⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨he, fun x y t ht ↦ ?_⟩
    linarith [(gap ht).1.trans (gap ht).2]

def share (q : ℝ) := (1 + 2 * q) / 3

/-- The protected amount is in the owner's disagreement payoff. -/
theorem allocation (hG : 0 ≤ G) (hq : q ≤ 1) :
    Nash ((1 - q) * G) (u - q * G) v w ↔
      u = share q * G ∧ v = (1 - q) * G / 3 ∧ w = (1 - q) * G / 3 := by
  rw [nash_iff (mul_nonneg (sub_nonneg.mpr hq) hG)]
  unfold share
  exact and_congr_left fun _ ↦ by constructor <;> intro h <;> linarith

/-- Gross savings relative to no adoption, before any transfers. -/
def gain (a B z : ℝ) := max 0 (1 - a * B) - max 0 (1 - (a + z) * B)

theorem gain_nonneg (hB : 0 < B) (hz : 0 ≤ z) : 0 ≤ gain a B z :=
  sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) hB.le) _))

def payoff (a B c k q z : ℝ) := share q * gain a B z - spend c k z

def response (a B c k q : ℝ) :=
  max 0 (min (1 / B - a) ((share q * B - c) / (2 * k)))

private theorem retained (hq : 0 ≤ q) : 0 < share q := by unfold share; linarith

private theorem scaled (hs : 0 < share q) (a B c k z : ℝ) :
    payoff a B c k q z = share q * (max 0 (1 - a * B) - total a B (c / share q) (k / share q) z) := by
  unfold payoff gain total spend
  field_simp
  ring

/-- Ex-ante best response to ex-post bargaining. The investor pays all
of the sunk expenditure but captures only the derived share of savings. -/
theorem response_iff (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hq : 0 ≤ q) :
    (0 ≤ z ∧ ∀ y, 0 ≤ y → payoff a B c k q y ≤ payoff a B c k q z) ↔
      z = response a B c k q := by
  have hs := retained hq
  have he : response a B c k q = choice a B (c / share q) (k / share q) 0 := by
    unfold response choice
    congr 2
    field_simp
    <;> ring
  rw [he, ← optimal_iff hB (div_nonneg hc hs.le) (div_pos hk hs) le_rfl]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  rw [scaled hs, scaled hs, mul_le_mul_iff_right₀ hs, sub_le_sub_iff_left]

/-- Bargaining cannot raise investment above the joint optimum. -/
theorem no_overinvestment (hB : 0 < B) (hk : 0 < k) (hq : q ≤ 1) :
    response a B c k q ≤ choice a B c k 0 := by
  have hs : share q ≤ 1 := by unfold share; linarith
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_of_le_one_left hB.le hs) le_rfl) (by positivity)))

/-- Hold-up is strict exactly when retained marginal savings fall short
of marginal expenditure at a positive efficient investment. -/
theorem underinvest_iff (hk : 0 < k) :
    response a B c k q < choice a B c k 0 ↔
      0 < choice a B c k 0 ∧ share q * B < c + 2 * k * choice a B c k 0 := by
  let x := choice a B c k 0
  have hd : 0 < 2 * k := by positivity
  rw [response, max_lt_iff, min_lt_iff]
  refine and_congr_right fun hx ↦ ?_
  have he : x = min (1 / B - a) ((B - c) / (2 * k)) := by
    exact max_eq_right (le_of_not_gt fun hm ↦ hx.ne (max_eq_left hm.le).symm)
  have hl : x ≤ 1 / B - a := he.trans_le (min_le_left _ _)
  change (1 / B - a < x ∨ (share q * B - c) / (2 * k) < x) ↔ share q * B < c + 2 * k * x
  rw [or_iff_right hl.not_gt, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

end MathEconLibExamples.SparseIndustry.Substitution.Adoption.Bargaining
