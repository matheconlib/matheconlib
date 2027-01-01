/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.QuantileBound
public import MathEconLib.Statistics.Subsampling.Threshold

/-!
# Transferring subsampling coverage to estimated block statistics

Any design with a finite, eventually nonempty collection of blocks can use
`transfer`. The statistical inputs are a weak limit for the target, a one-sided
concentration bound on ideal block counts, and a negligible fraction of blocks
whose approximation errors exceed each fixed tolerance. Indices and counts
may vary with the sample size. Probabilities of arbitrary sets are outer probabilities.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

variable {Ω : Type*} [MeasurableSpace Ω] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- At every fixed tolerance, the fraction of inaccurate blocks vanishes in
probability. No independence between feasible scores or uniform error bound is needed. -/
def Approximates (μ : Measure Ω) (Y Z : (n : ℕ) → Ω → ι n → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ γ : ℝ, 0 < γ → Tendsto
    (fun n => μ.real {ω | γ ≤ badFraction (Y n ω) (Z n ω) a}) atTop (𝓝 0)

/-- A design-specific upper-tail bound at one fixed threshold at a time.
The reference distribution may vary with n. -/
def ControlsCounts (μ : Measure Ω) (Y : (n : ℕ) → Ω → ι n → ℝ)
    (J : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ c t δ : ℝ, 0 < δ →
    (∀ᶠ n in atTop, (J n : Measure ℝ).real (Set.Iio c) ≤ t - δ) →
    Tendsto (fun n => μ.real {ω | t ≤ Quantile.below (Y n ω) c}) atTop (𝓝 0)

/-- Exact block values are a special case of the feasible array. -/
theorem approximates_self (μ : Measure Ω) (Y : (n : ℕ) → Ω → ι n → ℝ) :
    Approximates μ Y Y := by
  intro a ha γ hγ
  have hz (n : ℕ) (ω : Ω) : badFraction (Y n ω) (Y n ω) a = 0 :=
    badFraction_zero (by intro i; simpa using ha.le)
  simp [hz, not_le_of_gt hγ]

/-- The full-sample and block reference laws can converge along different
sequences. They need only approach the same law. The lower-tail premise
concerns the ideal array Y. The reported cutoff uses the feasible array Z. -/
theorem transfer (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n))
    (Y Z : (n : ℕ) → Ω → ι n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (J B : ℕ → ProbabilityMeasure ℝ) (F : ProbabilityMeasure ℝ)
    (hJ : ∀ n c, (J n : Measure ℝ).real (Set.Iic c) = μ.real {ω | U n ω ≤ c})
    (hweak : Tendsto J atTop (𝓝 F)) (hblock : Tendsto B atTop (𝓝 F))
    (hcounts : ControlsCounts μ Y B) (hs : Approximates μ Y Z)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      μ.real {ω | Quantile.empiricalCutoff (Z n ω) p < U n ω} ≤ 1 - p + ε := by
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨c, d, δ, hcd, hδ, hpair⟩ :=
    separated_thresholds J F hweak B hblock hp0 hp1 hq hcont he
  have hg : 0 < δ / 2 := half_pos hδ
  have hc := hcounts d (p - δ / 2) (δ / 2) hg
    (hpair.mono fun _ h => h.1.trans (by linarith))
  have ha := hs (d - c) (sub_pos.mpr hcd) _ hg
  filter_upwards [hne, hpair, hc.eventually (gt_mem_nhds he), ha.eventually (gt_mem_nhds he)]
    with n hn hb hcn han
  let _ := hn
  have hlo : μ.real {ω | p - δ / 2 ≤ Quantile.below (Y n ω) (c + (d - c))} ≤ ε / 3 := by
    rw [show c + (d - c) = d by ring]
    exact hcn.le
  have hhi := hb.2
  rw [hJ] at hhi
  have h := quantile_bound_of_approx μ (U n) (Y n) (Z n) (hU n) hp1.le hhi hlo han.le
  linarith

end MathEconLib.Statistics.Subsampling
