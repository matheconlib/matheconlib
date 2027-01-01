/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-!
# Public API pins for subsampling coverage

These clients import only the public umbrella. The shared centered coverage
result needs block growth; the all-subsets calibration wrapper keeps `BlockRate`.
-/

open MeasureTheory Filter
open scoped Topology
open MathEconLib.Statistics MathEconLib.Statistics.Subsampling

namespace SubsamplingPublicImport

example {n : ℕ} (z : Fin n → ℝ) (k : Fin n) :
    Quantile.empiricalCutoff z ((↑(k.val + 1) : ℝ) / (n : ℝ)) =
      MathEconLib.orderStatistics z k :=
  Quantile.empiricalCutoff_eq_orderStatistics z k

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

example (μ : Measure Ω) [IsProbabilityMeasure μ]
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
      μ.real {ω | Quantile.empiricalCutoff (Z n ω) p < U n ω} ≤ 1 - p + ε :=
  transfer μ U hU Y Z hne J B F hJ hweak hblock hcounts hs hp0 hp1 hq hcont

example (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    (T : (n : ℕ) → Ω → ι n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (hcounts : ControlsCounts P.μ (fun n ω i => a (b n) * |T n ω i - θ|)
      (fun n => rootLaw P (absoluteRoot estimate a θ)
        (measurable_absoluteRoot estimate hmeas a θ) (b n)))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |estimate n (P.data n ω) - θ| ≤
        intervalRadius (estimate n (P.data n ω)) (T n ω) (a n) (a (b n)) p} :=
  centered_coverage_of_counts P estimate hmeas a θ hb hpos hratio F hweak
    T hne hcounts hp0 hp1 hq hcont

example (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    (T : (n : ℕ) → Ω → ι n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (hcounts : ControlsCounts P.μ (fun n ω i => a (b n) * |T n ω i - θ|)
      (fun n => rootLaw P (absoluteRoot estimate a θ)
        (measurable_absoluteRoot estimate hmeas a θ) (b n)))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω |
        intervalRadius (estimate n (P.data n ω)) (T n ω) (a n) (a (b n)) p <
          |estimate n (P.data n ω) - θ|} ≤ 1 - p + ε :=
  centered_miss_of_counts P estimate hmeas a θ hb hpos hratio F hweak
    T hne hcounts hp0 hp1 hq hcont

example (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (rootLaw P R hR) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real (exceedance P R n (b n) p) ≤ 1 - p + ε :=
  pointwise_calibration P R hR hb F hweak hp0 hp1 hq hcont

end SubsamplingPublicImport
