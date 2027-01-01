/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rival-loss form of the price-cut test
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

variable {K : Type*} [Fintype K]

/-- The aggregate rival-loss expression at a candidate price multiplier. -/
noncomputable def rivalLoss (s t : K → ℝ) (r : ℝ) : ℝ :=
  ∑ k, s k * (s k - t k) / (r * t k - s k)

/-- The observable price-cut test expressed as a rival-loss bound, including
its finite-utility equality condition. -/
theorem priceCutTest_iff_rivalLoss {s t : K → ℝ} {r : ℝ}
    (hs : ∀ k, 0 < s k) (hr : 1 < r) :
    PriceCutTest s t r ↔
      (∀ k, s k < r * t k ∧ t k < s k) ∧
        (rivalLoss s t r < 1 - (∑ k, s k) ∨
          (rivalLoss s t r = 1 - (∑ k, s k) ∧
            ∀ i j, t i / s i = t j / s j)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hb (k : K) : (0 < priceCutMean s t r k ∧ priceCutMean s t r k < 1) ↔
      s k < r * t k ∧ t k < s k := by
    have hd := mul_pos hr1 (hs k)
    rw [priceCutMean, div_pos_iff_of_pos_right hd, div_lt_one hd]
    constructor
    · intro h
      refine ⟨by linarith [h.1], ?_⟩
      apply (mul_lt_mul_iff_right₀ hr0).mp
      nlinarith [h.2]
    · intro h
      constructor
      · linarith [h.1]
      · have := (mul_lt_mul_iff_right₀ hr0).mpr h.2
        nlinarith
  have he : (∀ i j, priceCutMean s t r i = priceCutMean s t r j) ↔
      ∀ i j, t i / s i = t j / s j := by
    have hf (k : K) : priceCutMean s t r k = (r * (t k / s k) - 1) / (r - 1) := by
      unfold priceCutMean
      have hk := (hs k).ne'
      have hrr := hr1.ne'
      field_simp
    simp_rw [hf, div_left_inj₀ hr1.ne']
    constructor <;> intro h i j
    · exact mul_left_cancel₀ hr0.ne' (by linarith [h i j])
    · rw [h i j]
  have hid (ht : ∀ k, s k < r * t k ∧ t k < s k) :
      (∑ k, s k / priceCutMean s t r k) + (r - 1) * (∑ k, s k) =
        r * (rivalLoss s t r + (∑ k, s k)) := by
    have hk (k : K) : s k / priceCutMean s t r k + (r - 1) * s k =
        r * (s k * (s k - t k) / (r * t k - s k) + s k) := by
      have hd := (sub_pos.mpr (ht k).1).ne'
      have hp := (hs k).ne'
      have hrr := hr1.ne'
      unfold priceCutMean
      field_simp
      ring
    calc
      _ = ∑ k, (s k / priceCutMean s t r k + (r - 1) * s k) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ k, r * (s k * (s k - t k) / (r * t k - s k) + s k) :=
        Finset.sum_congr rfl (fun k _ ↦ hk k)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
  unfold PriceCutTest
  dsimp only
  rw [show (∀ k, 0 < priceCutMean s t r k ∧ priceCutMean s t r k < 1) ↔
    (∀ k, s k < r * t k ∧ t k < s k) from forall_congr' hb]
  apply and_congr_right
  intro ht
  have hi := hid ht
  have hlt : (∑ k, s k / priceCutMean s t r k) < r - (r - 1) * (∑ k, s k) ↔
      rivalLoss s t r < 1 - (∑ k, s k) := by
    constructor
    · intro h
      apply (mul_lt_mul_iff_right₀ hr0).mp
      nlinarith
    · intro h
      have := (mul_lt_mul_iff_right₀ hr0).mpr h
      nlinarith
  have heq : (∑ k, s k / priceCutMean s t r k) = r - (r - 1) * (∑ k, s k) ↔
      rivalLoss s t r = 1 - (∑ k, s k) := by
    constructor
    · intro h
      apply mul_left_cancel₀ hr0.ne'
      nlinarith
    · intro h
      rw [h] at hi
      nlinarith
  rw [hlt, heq, he]

/-- Above all denominator thresholds, the rival-loss expression strictly
falls with the candidate multiplier when each rival loses positive share. -/
theorem rivalLoss_strictAntiOn [Nonempty K] {s t : K → ℝ}
    (ht : ∀ k, 0 < t k ∧ t k < s k) :
    StrictAntiOn (rivalLoss s t) {r : ℝ | ∀ k, s k < r * t k} := by
  intro a ha b _ hab
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro k _
  exact div_lt_div_of_pos_left
    (mul_pos (lt_trans (ht k).1 (ht k).2) (sub_pos.mpr (ht k).2))
    (sub_pos.mpr (ha k))
    (sub_lt_sub_right ((mul_lt_mul_iff_left₀ (ht k).1).mpr hab) (s k))

end MathEconLib.Examples.Econometrics.DemandInversion
