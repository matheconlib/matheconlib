/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# When does costly treatment mixing beat both uniform policies?

The incremental welfare of treatment lies in the sharp interval `[-a,b]`.
Treating share `p` costs `c * p * (1 - p)`, proportional to the frequency of
unlike pairs. Relative to an informed planner who can treat everyone or nobody,
worst regret is the larger endpoint loss plus this cost.

Even though regret need not be convex, only three policies matter. Mixing strictly
improves on both pure policies exactly below a critical cost. At equality the
balanced policy ties the better pure policy.
-/

public section

namespace MathEconLib.Decision.PolicyMixing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Worst regret for treatment share `p`, including the cost of mixing. -/
def regret (a b c p : K) : K := max (a * p) (b * (1 - p)) + c * p * (1 - p)

/-- Each side of the balanced policy lies above its endpoint chord. -/
theorem three_policy_bound {a b c p q : K} (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q < 1)
    (he : a * q = b * (1 - q)) :
    min (min a b) (regret a b c q) ≤ regret a b c p := by
  have hqv : regret a b c q = b * (1 - q) + c * q * (1 - q) := by
    simp [regret, he]
  let v := min (min a b) (regret a b c q)
  have ha : v ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb : v ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hv : v ≤ b * (1 - q) + c * q * (1 - q) := by
    rw [← hqv]
    exact min_le_right _ _
  change v ≤ _
  unfold regret
  rcases le_total p q with h | h
  · refine le_trans ?_ (add_le_add (le_max_right (a * p) (b * (1 - p))) le_rfl)
    apply le_of_mul_le_mul_left _ hq
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hv hp,
      mul_nonneg (mul_nonneg (mul_nonneg hc hp) hq.le) (sub_nonneg.mpr h)]
  · refine le_trans ?_ (add_le_add (le_max_left (a * p) (b * (1 - p))) le_rfl)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
    rw [← he] at hv
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hp'),
      mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hp'))
        (sub_nonneg.mpr hq'.le)) (sub_nonneg.mpr h)]

/-- The critical mixing cost is the smaller endpoint loss divided by the
larger one's share of total loss. The statement avoids division at the threshold. -/
theorem exists_strict_improvement_iff {a b c : K} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) :
    (∃ p : K, 0 ≤ p ∧ p ≤ 1 ∧ regret a b c p < min a b) ↔
      c * max a b < min a b * (a + b) := by
  have hs := add_pos ha hb
  let q := b / (a + b)
  have hq : 0 < q := div_pos hb hs
  have hq' : q < 1 := (div_lt_one hs).2 (by linarith)
  have he : a * q = b * (1 - q) := by unfold q; field_simp; ring
  have hval : regret a b c q = a * q + c * q * (1 - q) := by simp [regret, ← he]
  have hcrit : regret a b c q < min a b ↔ c * max a b < min a b * (a + b) := by
    rw [hval]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
      have hd : c * b < a * (a + b) ↔ c * q < a := by
        unfold q
        rw [← mul_div_assoc, div_lt_iff₀ hs]
      rw [hd]
      constructor
      · intro hlt
        apply lt_of_not_ge
        intro hn
        linarith only [hlt, mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hq'.le)]
      · intro hlt
        linarith only [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hq')]
    · rw [min_eq_right h, max_eq_left h, he]
      have hd : c * a < b * (a + b) ↔ c * (1 - q) < b := by
        have hh : 1 - q = a / (a + b) := by unfold q; field_simp; ring
        rw [hh, ← mul_div_assoc, div_lt_iff₀ hs]
      rw [hd]
      constructor
      · intro hlt
        apply lt_of_not_ge
        intro hn
        linarith only [hlt, mul_le_mul_of_nonneg_right hn hq.le]
      · intro hlt
        linarith only [mul_lt_mul_of_pos_right hlt hq]
  rw [← hcrit]
  constructor
  · rintro ⟨p, hp, hp', hl⟩
    exact (min_lt_iff.mp ((three_policy_bound hc hp hp' hq hq' he).trans_lt hl)).resolve_left
      (lt_irrefl _)
  · exact fun h => ⟨q, hq.le, hq'.le, h⟩

end MathEconLib.Decision.PolicyMixing
