/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileBounds
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A prescribed mean for a common monotone quantile selection

The feasible means are exactly the interval between the means of the two
attained envelopes. Convex interpolation gives a common monotone curve at
every intermediate mean, including when the endpoint means coincide.
Rank weights are supplied explicitly; interpreting this finite weighted mean
as a population or empirical mean requires the appropriate rank masses.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {P K : Type*} [LinearOrder K]

/-- Convex interpolation preserves monotonicity and all pool members' bands. -/
theorem IsBandSelection.convex {L U : P → K → ℝ} {g h : K → ℝ}
    (hg : IsBandSelection L U g) (hh : IsBandSelection L U h)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsBandSelection L U (fun k ↦ (1 - t) * g k + t * h k) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  constructor
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hg.1 hij) hs)
      (mul_le_mul_of_nonneg_left (hh.1 hij) ht₀)
  · intro p k
    have hgl := mul_le_mul_of_nonneg_left (hg.2 p k).1 hs
    have hgu := mul_le_mul_of_nonneg_left (hg.2 p k).2 hs
    have hhl := mul_le_mul_of_nonneg_left (hh.2 p k).1 ht₀
    have hhu := mul_le_mul_of_nonneg_left (hh.2 p k).2 ht₀
    constructor <;> nlinarith

variable [Fintype P] [Nonempty P] [Fintype K]

/-- A prescribed weighted mean is attainable exactly between the envelope means,
provided the bands admit a common monotone selection. -/
theorem exists_bandSelection_mean_iff (L U : P → K → ℝ) (μ : FinDist K) (m : ℝ) :
    (∃ g, IsBandSelection L U g ∧ μ.expect g = m) ↔
      BandsCompatible L U ∧
        μ.expect (lowerEnvelope L) ≤ m ∧ m ≤ μ.expect (upperEnvelope U) := by
  constructor
  · rintro ⟨g, hg, hm⟩
    refine ⟨(exists_bandSelection_iff L U).mp ⟨g, hg⟩, ?_, ?_⟩
    · simpa only [hm] using
        μ.expect_mono (lowerEnvelope L) g (fun k ↦ (bandSelection_bounds hg k).1)
    · simpa only [hm] using
        μ.expect_mono g (upperEnvelope U) (fun k ↦ (bandSelection_bounds hg k).2)
  · rintro ⟨hc, hl, hu⟩
    have hg := lowerEnvelope_isBandSelection hc
    have hh := upperEnvelope_isBandSelection hc
    let lo := μ.expect (lowerEnvelope L)
    let hi := μ.expect (upperEnvelope U)
    change lo ≤ m at hl
    change m ≤ hi at hu
    by_cases heq : lo = hi
    · refine ⟨lowerEnvelope L, hg, ?_⟩
      change lo = m
      linarith
    · have hpos : 0 < hi - lo := by
        have hle := hl.trans hu
        exact sub_pos.mpr (lt_of_le_of_ne hle heq)
      let t : ℝ := (m - lo) / (hi - lo)
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hpos.le
      have ht₁ : t ≤ 1 := by
        apply (div_le_iff₀ hpos).mpr
        linarith
      have ht : t * (hi - lo) = m - lo := div_mul_cancel₀ _ hpos.ne'
      refine ⟨fun k ↦ (1 - t) * lowerEnvelope L k + t * upperEnvelope U k,
        hg.convex hh ht₀ ht₁, ?_⟩
      have hmean :
          μ.expect (fun k ↦ (1 - t) * lowerEnvelope L k + t * upperEnvelope U k) =
            (1 - t) * lo + t * hi := by
        change μ.expect ((1 - t) • lowerEnvelope L + t • upperEnvelope U) = _
        rw [μ.expect_add, μ.expect_smul, μ.expect_smul]
        rfl
      rw [hmean]
      nlinarith

/-- The uniform tolerance needed for shape, cross-pool consistency and a given mean. -/
noncomputable def sharpMeanError [Nonempty K] (F : P → K → ℝ) (μ : FinDist K) (m : ℝ) : ℝ :=
  max (sharpError F) (max (μ.expect (lowerEnvelope F) - m) (m - μ.expect (upperEnvelope F)))

/-- Only two additional scalar inequalities are needed to preserve the specified
mean. The minimum error is attainable, including at a collapsed mean interval. -/
theorem exists_uniformSelection_mean_iff [Nonempty K] (F : P → K → ℝ) (μ : FinDist K)
    (m ε : ℝ) :
    (∃ g, UniformSelection F ε g ∧ μ.expect g = m) ↔ sharpMeanError F μ m ≤ ε := by
  have hlo : lowerEnvelope (fun p i ↦ F p i - ε) = fun i ↦ lowerEnvelope F i - ε := by
    funext i
    simp only [sub_eq_add_neg]
    exact (map_finset_sup' (OrderIso.addRight (-ε)) (prefix_nonempty i)
      (fun a : P × K ↦ F a.1 a.2)).symm
  have hhi : upperEnvelope (fun p i ↦ F p i + ε) = fun i ↦ upperEnvelope F i + ε := by
    funext i
    exact (map_finset_inf' (OrderIso.addRight ε) (suffix_nonempty i)
      (fun a : P × K ↦ F a.1 a.2)).symm
  have hc : BandsCompatible (fun p i ↦ F p i - ε) (fun p i ↦ F p i + ε) ↔
      sharpError F ≤ ε := by
    rw [← exists_bandSelection_iff, sharpError_le_iff, ← exists_uniformSelection_iff]
    simp_rw [uniformSelection_iff_bandSelection]
  simp_rw [uniformSelection_iff_bandSelection]
  rw [exists_bandSelection_mean_iff, hc, hlo, hhi, sharpMeanError, max_le_iff, max_le_iff]
  have hsub : μ.expect (fun i ↦ lowerEnvelope F i - ε) = μ.expect (lowerEnvelope F) - ε := by
    rw [μ.expect_sub (lowerEnvelope F) (fun _ ↦ ε), FinDist.expect_const]
  have hadd : μ.expect (fun i ↦ upperEnvelope F i + ε) = μ.expect (upperEnvelope F) + ε := by
    change μ.expect (upperEnvelope F + fun _ ↦ ε) = _
    rw [μ.expect_add, FinDist.expect_const]
  rw [hsub, hadd]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
