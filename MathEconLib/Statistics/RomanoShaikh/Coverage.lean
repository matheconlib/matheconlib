/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Asymptotic
public import MathEconLib.Statistics.RomanoShaikh.Procedure

/-!
# Subsampling inference for the entire identified set

Joseph P. Romano and Azeem M. Shaikh (2010), “Inference for the Identified
Set in Partially Identified Econometric Models”, Econometrica 78, 169–211.
<https://doi.org/10.3982/ECTA6706>

* `pointwise` proves Theorem 2.2 from weak convergence of the oracle law
  and continuity at its smallest p-quantile.
* `uniform` proves Theorem 2.3 from the one-sided condition (21).
  One sample-size bound works for every model in the class.

Both use all unordered subsamples. The desired coverage is p = 1 − α.
The conclusions use the eventual-ε form of the asymptotic inequalities.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {T : Score E Θ} {I : Set Θ} {b : ℕ → ℕ}

/-- Theorem 2.1 for any monotone family of critical values. Only the
true-set comparison and the oracle exceedance probability enter. -/
theorem stepDown_level {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → Θ → ℝ) (c : ℕ → Ω → Set Θ → ℝ) (I : Set Θ) (α : ℝ)
    (hm : ∀ n ω S, I ⊆ S → c n ω I ≤ c n ω S)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      μ.real {ω | ∃ θ ∈ I, c n ω I < Z n ω θ} ≤ α + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      μ.real {ω | ∃ j θ, θ ∈ I ∧
        θ ∉ stages (Z n) (c n) (fun _ => Set.univ) ω j} ≤ α + ε := by
  intro ε hε
  filter_upwards [hc ε hε] with n hn
  exact (measureReal_mono (error_subset_univ _ _ I (hm n))).trans hn

/-- Theorem 2.2. This proves true-set calibration, familywise error control,
and simultaneous coverage. No uniqueness of the quantile or strict increase
of the limiting CDF to the right of the quantile is required. -/
theorem pointwise (P : Sample Ω E) (h : Regular T I) (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Guarantees P T I n (b n) p ε := by
  intro ε hε
  filter_upwards [pointwise_calibration P (supremum T I) h.measurable hb F
    hweak hp0 hp1 hq hcont ε hε] with n hn
  exact guarantees_of_calibration P h (hb.fit n) hp0 hp1.le hn

variable {D : Type*}

/-- Equation (21) in eventual-ε form. Take one common statistic across the
model class. The sampling law and the set of true nulls may both vary.
The sign is important: only excess block CDF mass is controlled. -/
def OneSided (P : D → Sample Ω E) (T : Score E Θ) (I : D → Set Θ)
    (h : ∀ d, Regular T (I d)) (b : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ d x,
    (oracleLaw (P d) T (h d) (b n) : Measure ℝ).real (Set.Iic x) ≤
    (oracleLaw (P d) T (h d) n : Measure ℝ).real (Set.Iic x) + δ

/-- Theorem 2.3. Uniform validity requires no common limit distribution and
allows atoms. The class index d is quantified *after* the common sample size. -/
theorem uniform (P : D → Sample Ω E) (T : Score E Θ) (I : D → Set Θ)
    (h : ∀ d, Regular T (I d)) (hb : BlockRate b) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hdom : OneSided P T I h b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d, Guarantees (P d) T (I d) n (b n) p ε := by
  intro ε hε
  obtain ⟨δ, hδ, hcal⟩ := uniform_calibration (Ω := Ω) (E := E) hb hp0 hp1 ε hε
  filter_upwards [hcal, hdom δ hδ] with n hcn hdn d
  exact guarantees_of_calibration (P d) (h d) (hb.fit n) hp0 hp1.le
    (hcn (P d) (supremum T (I d)) (h d).measurable (hdn d))

end MathEconLib.Statistics.RomanoShaikh
