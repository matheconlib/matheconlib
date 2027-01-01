/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! Public import checks for exact consecutive-block calibration and step-down coverage. -/

open MeasureTheory Filter
open scoped Topology
open MathEconLib.Statistics

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {b : ℕ → ℕ}

example (P : Subsampling.Sample Ω E) (R : Subsampling.Root E)
    (hR : ∀ n, Measurable (R n)) (hb : Subsampling.BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (Subsampling.rootLaw P R hR) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω | Subsampling.partitionCutoff P R n (b n) p ω < R n (P.data n ω)} ≤
        1 - p + ε :=
  Subsampling.partition_pointwise_calibration P R hR hb F hweak hp0 hp1 hq hcont

example (P : Subsampling.Sample Ω E) {T : RomanoShaikh.Score E Θ} {I : Set Θ}
    (h : RomanoShaikh.Regular T I) (hb : Subsampling.BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (RomanoShaikh.oracleLaw P T h) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, RomanoShaikh.PartitionGuarantees P T I n (b n) p ε ∧
      P.μ.real {ω | ¬ I ⊆ RomanoShaikh.partitionRegion P T n (b n) p ω} ≤ 1 - p + ε :=
  (RomanoShaikh.partition_pointwise P h hb F hweak hp0 hp1 hq hcont ε hε).mono
    fun _ hn => ⟨hn, hn.miss⟩
