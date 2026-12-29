/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.IdentifiedInterval

/-!
# Deterministic interval censoring with an atomic oracle law

Every observation reports the same interval [L,U] inside [0,1]. The population
moment inequalities identify that interval. All true parameters have zero
sample violation, so the oracle law is exactly the point mass at zero at every
sample size. This verifies the one-sided distributional condition uniformly
over all intervals, including singleton intervals, and applies the atomic
uniform coverage theorem. No limit-law or continuity assumption is needed.
This is a deterministic censoring example, not a stochastic limit theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
open MathEconLib.Statistics.RomanoShaikh
open MathEconLib.Examples.Econometrics.IdentifiedInterval

namespace MathEconLib.Examples.Econometrics.IntervalCensoring

/-- All ordered endpoints of censoring intervals in [0,1]. -/
structure Interval where
  lower : Parameter
  upper : Parameter
  ordered : lower ≤ upper

/-- Every observation reports the same bounds under a Dirac sampling law. -/
def sample (d : Interval) : Sample ℝ (ℝ × ℝ) where
  μ := Measure.dirac 0
  probability := inferInstance
  X := fun _ _ => ((d.lower : ℝ), (d.upper : ℝ))
  measurable _ := measurable_const
  independent := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    simp [Measure.dirac_apply, Set.indicator, Finset.prod_boole]
  identical _ := IdentDistrib.refl measurable_const.aemeasurable

/-- The identified interval as a subset of the common parameter space. -/
def truth (d : Interval) : Set Parameter := Set.Icc d.lower d.upper

/-- Every true point has zero statistic, including at sample size zero. -/
theorem statistic_zero (d : Interval) (n : ℕ) (ω : ℝ)
    {θ : Parameter} (hθ : θ ∈ truth d) :
    statistic n ((sample d).data n ω) θ = 0 := by
  by_cases hn : n = 0
  · simp [statistic, violation, hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hlo : lowerMean ((sample d).data n ω) = d.lower := by
    simp [lowerMean, Sample.data, sample, mul_div_cancel_left₀ _ hn']
  have hup : upperMean ((sample d).data n ω) = d.upper := by
    simp [upperMean, Sample.data, sample, mul_div_cancel_left₀ _ hn']
  have hl : (d.lower : ℝ) - θ ≤ 0 := sub_nonpos.mpr hθ.1
  have hu : (θ : ℝ) - d.upper ≤ 0 := sub_nonpos.mpr hθ.2
  simp [statistic, violation, hlo, hup, max_eq_left (max_le hl hu)]

/-- The endpoint supremum is zero for every sample size and outcome. -/
theorem supremum_zero (d : Interval) (n : ℕ) (ω : ℝ) :
    supremum statistic (truth d) n ((sample d).data n ω) = 0 := by
  rw [truth, supremum_eq d.ordered]
  rw [statistic_zero d n ω ⟨le_rfl, d.ordered⟩,
    statistic_zero d n ω ⟨d.ordered, le_rfl⟩, max_self]

/-- The actual oracle law is the same atom at every sample size. -/
theorem oracleLaw_eq (d : Interval) (n : ℕ) :
    (oracleLaw (sample d) statistic (regular d.ordered) n : Measure ℝ) =
      Measure.dirac 0 := by
  change (sample d).μ.map (fun ω =>
    supremum statistic (truth d) n ((sample d).data n ω)) = _
  simp_rw [supremum_zero]
  simp [Measure.map_const]

/-- One-sided CDF approximation is exact, uniformly over all censoring intervals. -/
theorem oneSided (b : ℕ → ℕ) :
    OneSided sample statistic truth (fun d => regular d.ordered) b := by
  intro δ hδ
  exact Filter.Eventually.of_forall fun n d x => by
    dsimp [truth]
    rw [oracleLaw_eq, oracleLaw_eq]
    linarith

/-- Uniform simultaneous coverage, with every model premise discharged. -/
theorem coverage {b : ℕ → ℕ} (hb : BlockRate b) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : Interval,
      Guarantees (sample d) statistic (truth d) n (b n) p ε :=
  uniform sample statistic truth (fun d => regular d.ordered) hb hp0 hp1 (oneSided b)

end MathEconLib.Examples.Econometrics.IntervalCensoring
