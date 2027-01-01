/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.CHT.IntervalCoverage
public import MathEconLibExamples.Econometrics.IdentifiedInterval
public import MathEconLib.Statistics.RomanoShaikh.Partition
import MathEconLib.Statistics.Subsampling.Continuous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Subsampling coverage for stochastic interval data

For ordered endpoint observations, the Romano–Shaikh example's true-set
supremum is the square root of the CHT statistic. The CHT limit supplies the
oracle law for pointwise calibration with all subsets or consecutive blocks.
A target level above the limit CDF at zero gives a positive first crossing,
where the CDF is continuous.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
open MathEconLib.Statistics.RomanoShaikh
open MathEconLib.Statistics.Subsampling

namespace MathEconLib.Examples.Econometrics.IdentifiedInterval

open CHT

/-- Read the ordered pair of observations in the two Euclidean coordinates
used by the CHT limit theorem. -/
def toEndpoints (x : ℝ × ℝ) : IntervalData.Endpoints := WithLp.toLp 2 ![x.1, x.2]

private theorem measurable_toEndpoints : Measurable toEndpoints := by
  apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private theorem supremum_eq_sqrt_criterion {L U : Parameter} (hLU : L ≤ U)
    (n : ℕ) (x : Fin n → ℝ × ℝ) (horder : lowerMean x ≤ upperMean x) :
    supremum statistic (Set.Icc L U) n x = Real.sqrt ((n : ℝ) *
      sSup (IntervalData.criterion (lowerMean x) (upperMean x) ''
        Set.Icc (L : ℝ) (U : ℝ))) := by
  have hLU' : (L : ℝ) ≤ (U : ℝ) := hLU
  rw [supremum_eq hLU, IntervalData.worst_eq _ _ _ _ hLU' horder,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_monotone.map_max,
    Real.sqrt_sq (le_max_right _ _), Real.sqrt_sq (le_max_right _ _)]
  simp only [statistic, violation, ← mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  congr 1
  let a := lowerMean x - (L : ℝ)
  let b := (U : ℝ) - upperMean x
  let m := max (max a 0) (max b 0)
  have ha : a ≤ m := le_max_of_le_left (le_max_left _ _)
  have hb : b ≤ m := le_max_of_le_right (le_max_left _ _)
  have hzero : 0 ≤ m := le_max_of_le_left (le_max_right _ _)
  change max (max 0 (max a ((L : ℝ) - upperMean x)))
    (max 0 (max (lowerMean x - (U : ℝ)) b)) = m
  apply le_antisymm
  · apply max_le
    · exact max_le hzero (max_le ha ((sub_le_sub_right hLU' _).trans hb))
    · exact max_le hzero (max_le ((sub_le_sub_left hLU' _).trans ha) hb)
  · apply max_le
    · apply le_trans _ (le_max_left _ _)
      exact max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      exact max_le (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _)

private theorem sqrt_statistic_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Sample Ω (ℝ × ℝ)) {L U : Parameter} (hLU : L ≤ U)
    (hL : (∫ ω, (P.X 0 ω).1 ∂P.μ) = (L : ℝ))
    (hU : (∫ ω, (P.X 0 ω).2 ∂P.μ) = (U : ℝ))
    (hLp : MemLp (fun ω => toEndpoints (P.X 0 ω)) 2 P.μ)
    (horder : ∀ i, ∀ᵐ ω ∂P.μ, (P.X i ω).1 ≤ (P.X i ω).2) (n : ℕ) :
    Real.sqrt ∘ IntervalData.statistic (fun i ω => toEndpoints (P.X i ω)) P.μ n
      =ᵐ[P.μ] fun ω => supremum statistic (Set.Icc L U) n (P.data n ω) := by
  let X := fun i ω => toEndpoints (P.X i ω)
  have hX : Integrable (X 0) P.μ := hLp.integrable (by norm_num)
  have hmL : (∫ ω, X 0 ω ∂P.μ) 0 = (L : ℝ) := by
    let proj : IntervalData.Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 0
    change proj (∫ ω, X 0 ω ∂P.μ) = _
    rw [← proj.integral_comp_comm hX]
    exact hL
  have hmU : (∫ ω, X 0 ω ∂P.μ) 1 = (U : ℝ) := by
    let proj : IntervalData.Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 1
    change proj (∫ ω, X 0 ω ∂P.μ) = _
    rw [← proj.integral_comp_comm hX]
    exact hU
  filter_upwards [ae_all_iff.mpr horder] with ω hω
  have hlo : IntervalData.avg X n ω 0 = lowerMean (P.data n ω) := by
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (P.X i ω).1) =
      (∑ i : Fin n, (P.X i.val ω).1) / n
    rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun i => (P.X i ω).1) n]
  have hup : IntervalData.avg X n ω 1 = upperMean (P.data n ω) := by
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (P.X i ω).2) =
      (∑ i : Fin n, (P.X i.val ω).2) / n
    rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun i => (P.X i ω).2) n]
  have hmeans : lowerMean (P.data n ω) ≤ upperMean (P.data n ω) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hω i.val)) (Nat.cast_nonneg n)
  change Real.sqrt (IntervalData.statistic X P.μ n ω) = _
  rw [IntervalData.statistic, hlo, hup, hmL, hmU, supremum_eq_sqrt_criterion hLU n _ hmeans]

private theorem ordered_endpoints_calibration {Ω : Type*} [MeasurableSpace Ω]
    (P : Sample Ω (ℝ × ℝ)) {L U : Parameter} (hLU : L < U)
    (hL : (∫ ω, (P.X 0 ω).1 ∂P.μ) = (L : ℝ))
    (hU : (∫ ω, (P.X 0 ω).2 ∂P.μ) = (U : ℝ))
    (hLp : MemLp (fun ω => toEndpoints (P.X 0 ω)) 2 P.μ)
    (horder : ∀ i, ∀ᵐ ω ∂P.μ, (P.X i ω).1 ≤ (P.X i ω).2) :
    ∃ Q : ProbabilityMeasure IntervalData.Endpoints, IsGaussian (Q : Measure IntervalData.Endpoints) ∧
      let F := Q.map (Real.sqrt ∘ IntervalData.limitScore)
      Tendsto (oracleLaw P statistic (regular hLU.le)) atTop (𝓝 F) ∧
        ∀ p : ℝ, (F : Measure ℝ).real (Set.Iic 0) < p → p < 1 →
          ∃ q : ℝ, IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q ∧
            ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q := by
  let X := fun i ω => toEndpoints (P.X i ω)
  have hi : iIndepFun X P.μ := P.independent.comp _ (fun _ => measurable_toEndpoints)
  have hd : ∀ i, IdentDistrib (X i) (X 0) P.μ P.μ :=
    fun i => (P.identical i).comp measurable_toEndpoints
  have ho : ∀ i, ∀ᵐ ω ∂P.μ, X i ω 0 ≤ X i ω 1 := horder
  obtain ⟨Q, hGaussian, hproj, hclt⟩ := IntervalData.statistic_clt X P.μ hLp hi hd ho
  let F := Q.map (Real.sqrt ∘ IntervalData.limitScore)
  have hlaw : Tendsto (oracleLaw P statistic (regular hLU.le)) atTop (𝓝 F) :=
    ((hclt.continuous_comp Real.continuous_sqrt).congr
      (sqrt_statistic_ae_eq P hLU.le hL hU hLp horder) Filter.EventuallyEq.rfl).tendsto
  refine ⟨Q, hGaussian, hlaw, ?_⟩
  intro p hp hp1
  have hp0 := measureReal_nonneg.trans_lt hp
  obtain ⟨q, _, hq⟩ := exists_least_threshold (F : Measure ℝ) hp0 hp1
  have hqpos : 0 < q := by
    by_contra! hq0
    exact hp.not_ge (hq.1.trans (measureReal_mono (Set.Iic_subset_Iic.mpr hq0)))
  have hnull : (F : Measure ℝ) {q} = 0 := by
    rw [ProbabilityMeasure.map_apply' Q (by unfold IntervalData.limitScore; fun_prop)
      (measurableSet_singleton q)]
    refine measure_mono_null ?_
      (IntervalData.limitScore_level_null X P.μ hproj (c := q ^ 2) (by positivity))
    intro z hz
    have hzq : Real.sqrt (IntervalData.limitScore z) = q := hz
    have hz0 : 0 ≤ IntervalData.limitScore z := by
      unfold IntervalData.limitScore
      positivity
    change IntervalData.limitScore z = q ^ 2
    rw [← hzq, Real.sq_sqrt hz0]
  exact ⟨q, hq, continuous_cdf_at_of_zero _ hnull⟩

/-- The stochastic interval model supplies the oracle limit for the step-down
procedure. Each level above the limit CDF at zero has asymptotic coverage of
the whole identified interval under all-subsets subsampling. -/
theorem coverage_of_ordered_endpoints {Ω : Type*} [MeasurableSpace Ω]
    (P : Sample Ω (ℝ × ℝ)) {L U : Parameter} (hLU : L < U)
    (hL : (∫ ω, (P.X 0 ω).1 ∂P.μ) = (L : ℝ))
    (hU : (∫ ω, (P.X 0 ω).2 ∂P.μ) = (U : ℝ))
    (hLp : MemLp (fun ω => toEndpoints (P.X 0 ω)) 2 P.μ)
    (horder : ∀ i, ∀ᵐ ω ∂P.μ, (P.X i ω).1 ≤ (P.X i ω).2)
    {b : ℕ → ℕ} (hb : BlockRate b) :
    ∃ Q : ProbabilityMeasure IntervalData.Endpoints, IsGaussian (Q : Measure IntervalData.Endpoints) ∧
      let F := Q.map (Real.sqrt ∘ IntervalData.limitScore)
      Tendsto (oracleLaw P statistic (regular hLU.le)) atTop (𝓝 F) ∧
        ∀ p : ℝ, (F : Measure ℝ).real (Set.Iic 0) < p → p < 1 →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            Guarantees P statistic (Set.Icc L U) n (b n) p ε := by
  obtain ⟨Q, hGaussian, hlaw, hcal⟩ :=
    ordered_endpoints_calibration P hLU hL hU hLp horder
  refine ⟨Q, hGaussian, hlaw, ?_⟩
  intro p hp hp1
  obtain ⟨q, hq, hcont⟩ := hcal p hp hp1
  exact coverage P hLU hb _ hlaw (measureReal_nonneg.trans_lt hp) hp1 hq hcont

/-- Both procedures cover the whole stochastic identified interval with the
same asymptotic lower guarantee. For each level above the common limit CDF at
zero, the eventual guarantee holds for all subsets and consecutive complete
blocks on the same sample sizes. -/
theorem coverage_by_both_designs_of_ordered_endpoints {Ω : Type*} [MeasurableSpace Ω]
    (P : Sample Ω (ℝ × ℝ)) {L U : Parameter} (hLU : L < U)
    (hL : (∫ ω, (P.X 0 ω).1 ∂P.μ) = (L : ℝ))
    (hU : (∫ ω, (P.X 0 ω).2 ∂P.μ) = (U : ℝ))
    (hLp : MemLp (fun ω => toEndpoints (P.X 0 ω)) 2 P.μ)
    (horder : ∀ i, ∀ᵐ ω ∂P.μ, (P.X i ω).1 ≤ (P.X i ω).2)
    {b : ℕ → ℕ} (hb : BlockRate b) :
    ∃ Q : ProbabilityMeasure IntervalData.Endpoints, IsGaussian (Q : Measure IntervalData.Endpoints) ∧
      let F := Q.map (Real.sqrt ∘ IntervalData.limitScore)
      Tendsto (oracleLaw P statistic (regular hLU.le)) atTop (𝓝 F) ∧
        ∀ p : ℝ, (F : Measure ℝ).real (Set.Iic 0) < p → p < 1 →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            Guarantees P statistic (Set.Icc L U) n (b n) p ε ∧
              PartitionGuarantees P statistic (Set.Icc L U) n (b n) p ε := by
  obtain ⟨Q, hGaussian, hlaw, hcal⟩ :=
    ordered_endpoints_calibration P hLU hL hU hLp horder
  refine ⟨Q, hGaussian, hlaw, ?_⟩
  intro p hp hp1 ε hε
  obtain ⟨q, hq, hcont⟩ := hcal p hp hp1
  have hp0 := measureReal_nonneg.trans_lt hp
  exact (coverage P hLU hb _ hlaw hp0 hp1 hq hcont ε hε).and
    (partition_pointwise P (regular hLU.le) hb _ hlaw hp0 hp1 hq hcont ε hε)

end MathEconLib.Examples.Econometrics.IdentifiedInterval
