/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Centered
public import MathEconLib.Statistics.Subsampling.Partition

/-!
# Inference with disjoint blocks

Evaluate the estimator on each complete block of consecutive observations
and once on the full sample. Any final incomplete block enters only the
full-sample estimate. The same centering argument covers all subsets and
this cheaper partition design.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The radius using exactly `n / b` evaluations on disjoint blocks. -/
def partitionRadius (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ) (a : ℕ → ℝ)
    (n b : ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  intervalRadius (estimate n (P.data n ω))
    (fun j => estimate b (partitionBlock P n b ω j)) (a n) (a b) p

/-- The partition radius is measurable whenever at least one full block fits. -/
theorem measurable_partitionRadius (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ) (hmeas : ∀ n, Measurable (estimate n))
    (a : ℕ → ℝ) {n b : ℕ} (hne : Nonempty (Fin (n / b)))
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Measurable (partitionRadius P estimate a n b p) :=
  measurable_intervalRadius
    (x := fun ω => estimate n (P.data n ω))
    (y := fun ω j => estimate b (partitionBlock P n b ω j))
    ((hmeas n).comp (Measurable.of_eval fun i => P.measurable i.val))
    (fun j => (hmeas b).comp (Measurable.of_eval fun i => P.measurable (j.val * b + i.val)))
    (a n) (a b) hp hp1

/-- Intervals based on disjoint blocks have asymptotic coverage at least `p`.
The interval radius is the feasible block quantile divided by the full-sample
normalization, so this conclusion is in the estimator's original units. -/
theorem partition_interval_coverage (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : BlockRate b)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |estimate n (P.data n ω) - θ| ≤
        partitionRadius P estimate a n (b n) p ω} :=
  centered_coverage_of_counts P estimate hmeas a θ hb.grow hpos hratio F hweak
    (fun n ω j => estimate (b n) (partitionBlock P n (b n) ω j))
    (partition_nonempty hb) (partition_counts P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ) hb) hp0 hp1 hq hcont

end MathEconLib.Statistics.Subsampling
