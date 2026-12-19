/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.QuantileBound
public import MathEconLib.Statistics.Subsampling.Tail
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-!
# A finite-sample bound for subsampling critical values

For a real root computed from an i.i.d. sample, control the chance that the
full-sample root exceeds the lower empirical quantile over all subsamples.
One deterministic threshold separates the two errors. The subsample test
uses strict inequality there, so the bound remains valid at an atom.

This module has no parameter space or step-down assumptions.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling


/-- An i.i.d. sequence, including its underlying probability law.
The observation space may contain vectors, clusters or other measurable objects. -/
structure Sample (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] where
  /-- Probability measure on the underlying sample space. -/
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  /-- Observation at each index of the sample sequence. -/
  X : ℕ → Ω → E
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X μ
  identical : ∀ i, IdentDistrib (X i) (X 0) μ μ

attribute [instance] Sample.probability

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- A statistic indexed by the sample size, including its normalization. -/
abbrev Root (E : Type*) := (n : ℕ) → (Fin n → E) → ℝ

/-- The first n observations. -/
def Sample.data (P : Sample Ω E) (n : ℕ) (ω : Ω) : Fin n → E :=
  fun i => P.X i.val ω

/-- Observations in an unordered subsample, listed by increasing original index. -/
def Sample.block (P : Sample Ω E) {n b : ℕ} (ω : Ω)
    (s : AllSubsets.Subset n b) : Fin b → E :=
  fun i => P.X (AllSubsets.enum s i).val.val ω

/-- Every subset exists in the averaging population exactly once. -/
theorem subsets_nonempty {n b : ℕ} (hfit : b ≤ n) :
    Nonempty (AllSubsets.Subset n b) :=
  ⟨AllSubsets.imageSubset (Permutations.initialEmbedding hfit)
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h))⟩

variable (P : Sample Ω E) (R : Root E)

/-- The distribution of the n-observation root under the sampling law. -/
def rootLaw (hR : ∀ n, Measurable (R n)) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨P.μ.map (fun ω => R n (P.data n ω)),
    (Measure.isProbabilityMeasure_map_iff
      ((hR n).comp (Measurable.of_eval fun i => P.measurable i.val)).aemeasurable).2
        P.probability⟩

/-- Transform probabilities of events in the root's law back to the original data. -/
theorem rootLaw_apply (hR : ∀ n, Measurable (R n)) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (rootLaw P R hR n : Measure ℝ).real A = P.μ.real {ω | R n (P.data n ω) ∈ A} :=
  map_measureReal_apply ((hR n).comp (Measurable.of_eval fun i => P.measurable i.val)) hA

/-- Root values on all unordered subsamples, before taking a quantile. -/
def blockValues (n b : ℕ) (ω : Ω) (s : AllSubsets.Subset n b) : ℝ :=
  R b (P.block ω s)

/-- The all-subsets quantile. Evaluation at b uses the b-sample normalization. -/
def blockCutoff (n b : ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  Quantile.empiricalCutoff (blockValues P R n b ω) p

/-- Exceedance of the estimated critical value by the full-sample root. -/
def exceedance (n b : ℕ) (p : ℝ) : Set Ω :=
  {ω | blockCutoff P R n b p ω < R n (P.data n ω)}

/-- The finite-sample cost of learning the cutoff from overlapping blocks. -/
def penalty (n b : ℕ) (δ : ℝ) : ℝ := (1 / ((n / b : ℕ) : ℝ)) / δ ^ 2

/-- The only part of the calibration proof that uses i.i.d. observations.
This upper bound concerns the empirical mass strictly below one threshold. -/
theorem strict_tail_bound (hR : ∀ n, Measurable (R n)) {n b : ℕ}
    (hb : 0 < b) (hfit : b ≤ n) {c t δ : ℝ} (hδ : 0 < δ)
    (hlo : (rootLaw P R hR b : Measure ℝ).real (Set.Iio c) ≤ t - δ) :
    P.μ.real {ω | t ≤ Quantile.below (blockValues P R n b ω) c} ≤ penalty n b δ := by
  rw [rootLaw_apply P R hR b measurableSet_Iio] at hlo
  exact AllSubsets.lowerTail P.measurable P.independent P.identical
    (hR b) hb hfit (c := c) (p := t) hδ hlo

/-- If the b-sample strict lower tail falls short of p by δ, a cutoff
below c requires a deviation of at least δ in its empirical estimate. -/
theorem prob_blockCutoff_lt (hR : ∀ n, Measurable (R n)) {n b : ℕ}
    (hb : 0 < b) (hfit : b ≤ n) {c p δ : ℝ} (hp1 : p ≤ 1) (hδ : 0 < δ)
    (hlo : (rootLaw P R hR b : Measure ℝ).real (Set.Iio c) ≤ p - δ) :
    P.μ.real {ω | blockCutoff P R n b p ω < c} ≤ penalty n b δ := by
  let _ := subsets_nonempty hfit
  refine le_trans (measureReal_mono ?_) (strict_tail_bound P R hR hb hfit hδ hlo)
  intro ω hω
  exact le_of_not_gt fun h => (not_lt_of_ge
    (Quantile.le_empiricalCutoff_of_below
      (z := fun s : AllSubsets.Subset n b => R b (P.block ω s)) (c := c) hp1 h)) hω

/-- A single deterministic comparison threshold suffices for calibration.
There is no independence assumption between the statistic and its estimated cutoff. -/
theorem calibration_bound (hR : ∀ n, Measurable (R n)) {n b : ℕ}
    (hb : 0 < b) (hfit : b ≤ n) {c p δ η : ℝ} (hp1 : p ≤ 1) (hδ : 0 < δ)
    (hlo : (rootLaw P R hR b : Measure ℝ).real (Set.Iio c) ≤ p - δ)
    (hhi : p - η ≤ (rootLaw P R hR n : Measure ℝ).real (Set.Iic c)) :
    P.μ.real (exceedance P R n b p) ≤ 1 - p + η + penalty n b δ := by
  let _ := subsets_nonempty hfit
  rw [rootLaw_apply P R hR n measurableSet_Iic] at hhi
  exact quantile_bound P.μ (fun ω => R n (P.data n ω)) (blockValues P R n b)
    ((hR n).comp (Measurable.of_eval fun i => P.measurable i.val)) (c := c)
    hp1 hhi (strict_tail_bound P R hR hb hfit hδ hlo)

end MathEconLib.Statistics.Subsampling
