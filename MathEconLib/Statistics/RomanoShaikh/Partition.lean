/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Procedure
public import MathEconLib.Statistics.Subsampling.Partition
import Mathlib.Tactic.Linarith

/-!
# Romano–Shaikh step-down inference with consecutive blocks

This adapts Algorithm 2.1 of Romano and Shaikh (2010) to consecutive
complete blocks. Every candidate-set supremum uses the same blocks.
Count concentration calibrates the cutoff for the true set under weak
convergence and continuity at the first quantile crossing. Monotonicity
of the empirical cutoff then protects the full identified set throughout
the step-down path.

## References

* Joseph P. Romano and Azeem M. Shaikh (2010), *Inference for the Identified
  Set in Partially Identified Econometric Models*, Econometrica **78**(1),
  169–211. [DOI: 10.3982/ECTA6706](https://doi.org/10.3982/ECTA6706).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

open Subsampling (partitionBlock partitionCutoff partition_nonempty partition_pointwise_calibration)

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The empirical quantile of candidate-set suprema on the consecutive
complete blocks of size `b` in the sample of size `n`. -/
def partitionCritical (P : Sample Ω E) (T : Score E Θ)
    (n b : ℕ) (p : ℝ) (ω : Ω) (K : Set Θ) : ℝ :=
  partitionCutoff P (supremum T K) n b p ω

/-- The parameters accepted at every step using consecutive-block cutoffs. -/
def partitionRegion (P : Sample Ω E) (T : Score E Θ) (n b : ℕ) (p : ℝ) : Ω → Set Θ :=
  finalRegion (observed P T n) (partitionCritical P T n b p) (fun _ => Set.univ)

/-- A true hypothesis is rejected at some stage of the consecutive-block procedure. -/
def partitionFalseRejection (P : Sample Ω E) (T : Score E Θ)
    (I : Set Θ) (n b : ℕ) (p : ℝ) : Set Ω :=
  {ω | ∃ j θ, θ ∈ I ∧ θ ∉ stages (observed P T n)
    (partitionCritical P T n b p) (fun _ => Set.univ) ω j}

/-- The empirical cutoff is monotone under candidate-set inclusion when both
sets use the same consecutive blocks and the smaller set is nonempty. -/
theorem partitionCritical_mono (P : Sample Ω E) {T : Score E Θ} {I : Set Θ}
    (h : Regular T I) {n b : ℕ} (hblocks : Nonempty (Fin (n / b)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ω : Ω) (A B : Set Θ)
    (hne : A.Nonempty) (hAB : A ⊆ B) :
    partitionCritical P T n b p ω A ≤ partitionCritical P T n b p ω B := by
  let _ := hblocks
  unfold partitionCritical partitionCutoff
  apply Quantile.empiricalCutoff_mono hp0 hp1
  intro j
  exact csSup_le_csSup (h.bddAbove B b (partitionBlock P n b ω j))
    (hne.image _) (Set.image_mono hAB)

/-- The oracle exceedance, familywise error, and simultaneous coverage
bounds at the given tolerance. The outer miss bound also controls inner
coverage when the event's measurability has yet to be established. -/
structure PartitionGuarantees (P : Sample Ω E) (T : Score E Θ) (I : Set Θ)
    (n b : ℕ) (p ε : ℝ) : Prop where
  oracle : P.μ.real {ω | partitionCritical P T n b p ω I < supremum T I n (P.data n ω)} ≤
    1 - p + ε
  fwer : P.μ.real (partitionFalseRejection P T I n b p) ≤ 1 - p + ε
  miss : P.μ.real {ω | ¬ I ⊆ partitionRegion P T n b p ω} ≤ 1 - p + ε
  coverage : p - ε ≤ P.μ.real {ω | I ⊆ partitionRegion P T n b p ω}

/-- Pointwise asymptotic coverage of the entire identified set and familywise
error control for the consecutive-block step-down procedure. -/
theorem partition_pointwise (P : Sample Ω E) {T : Score E Θ} {I : Set Θ}
    (h : Regular T I) {b : ℕ → ℕ} (hb : Subsampling.BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PartitionGuarantees P T I n (b n) p ε := by
  intro ε hε
  filter_upwards [partition_nonempty hb,
    partition_pointwise_calibration P (supremum T I) h.measurable hb F hweak
      hp0 hp1 hq hcont ε hε] with n hblocks hc
  have hsubset : partitionFalseRejection P T I n (b n) p ⊆
      {ω | partitionCritical P T n (b n) p ω I < supremum T I n (P.data n ω)} := by
    refine (error_subset_univ _ _ I (fun ω K =>
      partitionCritical_mono P h hblocks hp0 hp1.le ω I K h.nonempty)).trans ?_
    rintro ω ⟨θ, hθ, hgt⟩
    exact hgt.trans_le (h.le_supremum n (P.data n ω) hθ)
  have hf := (measureReal_mono (μ := P.μ) hsubset).trans hc
  have hm : P.μ.real {ω | ¬ I ⊆ partitionRegion P T n (b n) p ω} ≤ 1 - p + ε := by
    rw [partitionRegion, finalRegion_error_eq]
    exact hf
  refine ⟨hc, hf, hm, ?_⟩
  have hcov := coverage_of_miss (μ := P.μ)
    (A := {ω | I ⊆ partitionRegion P T n (b n) p ω}) hm
  linarith

end MathEconLib.Statistics.RomanoShaikh
