/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Calibration
public import MathEconLib.Statistics.Subsampling.Transfer
public import Mathlib.Data.Nat.Sqrt

/-!
# Pointwise and uniform asymptotic calibration of subsampling quantiles

`pointwise_calibration` gives lower coverage from weak convergence and a continuous
first quantile crossing, following the subsampling method of Politis and Romano
(1994). `uniform_calibration` implements the upper-quantile direction of Romano
and Shaikh (2012), Theorem 2.1(i), as an epsilon–delta implication: a common
one-sided finite-sample CDF comparison implies a common eventual miss bound.
A client must verify that comparison uniformly over its chosen family of laws.
The opposite tail, two-sided root quantiles, bootstrap results, and the uniform
estimated-root extension in their Theorem 2.2 are not formalized here. Neither
calibration theorem claims convergence of coverage to the nominal level.

## References

* Dimitris N. Politis and Joseph P. Romano (1994), *Large Sample Confidence Regions
  Based on Subsamples under Minimal Assumptions*, Annals of Statistics **22**(4),
  2031–2050. [DOI: 10.1214/aos/1176325770](https://doi.org/10.1214/aos/1176325770).
* Joseph P. Romano and Azeem M. Shaikh (2012), *On the Uniform Asymptotic Validity of
  Subsampling and the Bootstrap*, Annals of Statistics **40**(6), 2798–2822,
  Theorem 2.1(i). [DOI: 10.1214/12-AOS1051](https://doi.org/10.1214/12-AOS1051).
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

/-- Subsample sizes grow while remaining a vanishing fraction of the sample. -/
structure BlockRate (b : ℕ → ℕ) : Prop where
  fit : ∀ n, b n ≤ n
  grow : Tendsto b atTop atTop
  small : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- Every fixed positive threshold gap has a vanishing subsampling penalty.
The formula also tends to zero at other fixed values under real division. -/
theorem penalty_tendsto_zero {b : ℕ → ℕ} (hb : BlockRate b) (δ : ℝ) :
    Tendsto (fun n => penalty n (b n) δ) atTop (𝓝 0) := by
  have hK := Subsampling.Permutations.floor_blocks_tendsto id b hb.fit hb.grow hb.small
  simpa [penalty] using
    (tendsto_one_div_atTop_nhds_zero_nat.comp hK).div_const (δ ^ 2)

/-- A concrete admissible subsampling schedule, including a harmless value at n = 0. -/
theorem sqrt_blockRate : BlockRate Nat.sqrt := by
  have hg : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k * k)] with n hn using Nat.le_sqrt.mpr hn
  refine ⟨Nat.sqrt_le_self, hg, ?_⟩
  have hupper : Tendsto (fun n : ℕ => 1 / (n.sqrt : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hg).const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hn
  rw [div_le_div_iff₀ hn' hs, one_mul]
  exact_mod_cast Nat.sqrt_le n

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- For all-subsets subsampling the fraction of inaccurate block scores
must vanish in probability at each fixed positive tolerance. -/
def Stable (P : Sample Ω E) (R : Root E) (b : ℕ → ℕ)
    (Z : (n : ℕ) → Ω → AllSubsets.Subset n (b n) → ℝ) : Prop :=
  Approximates P.μ (fun n => blockValues P R n (b n)) Z

/-- The iid all-subsets design verifies the count bound without assuming that
the overlapping blocks are independent. -/
theorem controlsCounts_iid (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b) :
    ControlsCounts P.μ (fun n => blockValues P R n (b n)) (fun n => rootLaw P R hR (b n)) := by
  intro c t δ hδ hlo
  apply tendsto_order.2
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro ε hε
    filter_upwards [hlo, hb.grow.eventually (eventually_gt_atTop 0),
      (penalty_tendsto_zero hb δ).eventually (gt_mem_nhds hε)] with n hn hpos hpen
    exact lt_of_le_of_lt (strict_tail_bound P R hR hpos (hb.fit n) hδ hn) hpen

/-- A feasible score may depend on the entire sample, provided it is close
to the ideal score on all but a vanishing fraction of blocks. -/
theorem pointwise_feasible (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (rootLaw P R hR) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q)
    (Z : (n : ℕ) → Ω → AllSubsets.Subset n (b n) → ℝ) (hs : Stable P R b Z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω | Quantile.empiricalCutoff (Z n ω) p < R n (P.data n ω)} ≤ 1 - p + ε :=
  transfer P.μ (fun n ω => R n (P.data n ω))
    (fun n => (hR n).comp (Measurable.of_eval fun i => P.measurable i.val))
    (fun n => blockValues P R n (b n)) Z (Eventually.of_forall fun n => subsets_nonempty (hb.fit n))
    (rootLaw P R hR) (fun n => rootLaw P R hR (b n)) F
    (fun n _ => rootLaw_apply P R hR n measurableSet_Iic)
    hweak (hweak.comp hb.grow) (controlsCounts_iid P R hR hb) hs hp0 hp1 hq hcont

/-- Weak convergence and a continuous smallest quantile crossing yield
pointwise asymptotic control of the exceedance probability. -/
theorem pointwise_calibration (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (rootLaw P R hR) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real (exceedance P R n (b n) p) ≤ 1 - p + ε :=
  pointwise_feasible P R hR hb F hweak hp0 hp1 hq hcont
    (fun n => blockValues P R n (b n)) (approximates_self P.μ _)

/-- One-sided CDF approximation gives a common asymptotic calibration bound,
uniform over all sampling laws and measurable root families. -/
theorem uniform_calibration {b : ℕ → ℕ} (hb : BlockRate b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ (P : Sample Ω E) (R : Root E) (hR : ∀ k, Measurable (R k)),
        (∀ x : ℝ, (rootLaw P R hR (b n) : Measure ℝ).real (Set.Iic x) ≤
          (rootLaw P R hR n : Measure ℝ).real (Set.Iic x) + δ) →
        P.μ.real (exceedance P R n (b n) p) ≤ 1 - p + ε := by
  let δ := min (p / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδp : δ < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  have hpen := (penalty_tendsto_zero hb δ).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  filter_upwards [hpen, (tendsto_atTop.1 hb.grow) 1] with n hpn hpos
  intro P R hR hdom
  obtain ⟨c, hlo, hhi⟩ := uniform_threshold
    (rootLaw P R hR (b n) : Measure ℝ) (rootLaw P R hR n : Measure ℝ)
    hδ hδp hp1 hdom
  have h := calibration_bound P R hR (by omega : 0 < b n) (hb.fit n)
    hp1.le hδ hlo hhi
  linarith

end MathEconLib.Statistics.Subsampling
