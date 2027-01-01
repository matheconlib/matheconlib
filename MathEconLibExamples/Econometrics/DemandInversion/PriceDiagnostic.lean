/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceIdentification
import Mathlib.Tactic.SplitIfs

/-!
# An exact rational price-cut diagnostic

The checker first validates a nonempty rival set, both share vectors, and the multiplier.
It checks the strict rival inequalities before evaluating any division.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

/-- The first failed stage of the exact price-cut test, or a successful fit. -/
inductive PriceCutVerdict where
  | invalidInput
  | rivalFailure
  | excessLoss
  | excludedEndpoint
  | fits
  deriving Repr, DecidableEq

/-- Decide the population-share test using exact rational arithmetic.
The equality endpoint is included only when all proportional losses agree. -/
def diagnosePriceCut {K : Type*} [Fintype K] (s t : K → ℚ) (r : ℚ) :
    PriceCutVerdict :=
  if 0 < Fintype.card K ∧ 1 < r ∧ (∀ k, 0 < s k) ∧ (∀ k, 0 < t k) ∧
      (∑ k, s k) < 1 ∧ (∑ k, t k) < 1 then
    if ∀ k, s k < r * t k ∧ t k < s k then
      let loss := ∑ k, s k * (s k - t k) / (r * t k - s k)
      let focal := 1 - ∑ k, s k
      if loss < focal then .fits
      else if loss = focal then
        if ∀ i j, t i / s i = t j / s j then .fits else .excludedEndpoint
      else .excessLoss
    else .rivalFailure
  else .invalidInput

/-- For valid rational inputs, the executable verdict agrees exactly with
existence of a stable random-intercept population at the real-valued inputs. -/
theorem diagnosePriceCut_eq_fits_iff {K : Type*} [Fintype K] [Nonempty K]
    {s t : K → ℚ} {r : ℚ}
    (hr : 1 < r) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hss : (∑ k, s k) < 1) (hts : (∑ k, t k) < 1) :
    diagnosePriceCut s t r = .fits ↔
      HasPriceCutFit (fun k ↦ (s k : ℝ)) (fun k ↦ (t k : ℝ)) (r : ℝ) := by
  have hsR : ∀ k, 0 < (s k : ℝ) := by exact_mod_cast hs
  have hrR : 1 < (r : ℝ) := by exact_mod_cast hr
  rw [hasPriceCutFit_iff_rivalLoss hsR hrR]
  have hcast :
      ((∀ k, s k < r * t k ∧ t k < s k) ∧
        ((∑ k, s k * (s k - t k) / (r * t k - s k)) < 1 - (∑ k, s k) ∨
          ((∑ k, s k * (s k - t k) / (r * t k - s k)) = 1 - (∑ k, s k) ∧
            ∀ i j, t i / s i = t j / s j))) ↔
      ((∀ k, (s k : ℝ) < (r : ℝ) * (t k : ℝ) ∧ (t k : ℝ) < (s k : ℝ)) ∧
        (rivalLoss (fun k ↦ (s k : ℝ)) (fun k ↦ (t k : ℝ)) (r : ℝ) <
            1 - (∑ k, (s k : ℝ)) ∨
          (rivalLoss (fun k ↦ (s k : ℝ)) (fun k ↦ (t k : ℝ)) (r : ℝ) =
              1 - (∑ k, (s k : ℝ)) ∧
            ∀ i j, (t i : ℝ) / (s i : ℝ) = (t j : ℝ) / (s j : ℝ)))) := by
    dsimp only [rivalLoss]
    norm_cast
  rw [← hcast]
  have hv : 0 < Fintype.card K ∧ 1 < r ∧ (∀ k, 0 < s k) ∧ (∀ k, 0 < t k) ∧
      (∑ k, s k) < 1 ∧ (∑ k, t k) < 1 := ⟨Fintype.card_pos, hr, hs, ht, hss, hts⟩
  simp only [diagnosePriceCut, hv]
  split_ifs <;> simp_all

end MathEconLib.Examples.Econometrics.DemandInversion
