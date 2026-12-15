/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Grid
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Functional Gaussian limits from sub-Gaussian grid energies

Exponential summability of scaled sub-Gaussian proxies replaces summability
of scaled second moments in the tightness argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E ι : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma subgaussian_mono {Y : Ω → ℝ} {μ : Measure Ω} {c d : ℝ≥0}
    (h : HasSubgaussianMGF Y c μ) (hcd : c ≤ d) : HasSubgaussianMGF Y d μ := by
  refine ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) (sq_nonneg t)) (by norm_num)

/-- The same sub-Gaussian proxy controls each normalized iid scalar projection. -/
theorem subgaussian_normalized_projection
    [MeasurableSpace E] [BorelSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (L : E →L[ℝ] ℝ) (c : ℝ≥0) (hsub : HasSubgaussianMGF (L ∘ X 0) c μ) (n : ℕ) :
    HasSubgaussianMGF (L ∘ normalized X n) c μ := by
  have hs := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable))
    (c := fun _ ↦ c) (s := Finset.range n)
    (fun i _ ↦ hsub.congr_identDistrib ((hident i).comp L.continuous.measurable).symm)
  have hs' : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, L (X i ω))
      ((n : ℝ≥0) * c) μ := by simpa using hs
  have hp : (NNReal.mk (((Real.sqrt n)⁻¹) ^ 2) (sq_nonneg _)) * ((n : ℝ≥0) * c) ≤ c := by
    apply NNReal.coe_le_coe.mp
    change ((Real.sqrt n)⁻¹) ^ 2 * ((n : ℝ) * (c : ℝ)) ≤ (c : ℝ)
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp [hn']
  simpa [Function.comp_def, normalized, map_smul, map_sum] using
    subgaussian_mono (hs'.const_mul (Real.sqrt n)⁻¹) hp

private lemma subgaussian_norm_tail {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ≥0} (h : HasSubgaussianMGF Y c μ) {u : ℝ} (hu : 0 ≤ u) :
    μ {ω | u < ‖Y ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (c : ℝ)))) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
  have hset : {ω | u < ‖Y ω‖} ⊆ {ω | u ≤ Y ω} ∪ {ω | u ≤ -Y ω} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq]
    change u < ‖Y ω‖ at hω
    rw [Real.norm_eq_abs, lt_abs] at hω
    rcases hω with hω | hω
    · exact Or.inl hω.le
    · exact Or.inr (by linarith)
  exact (measureReal_mono hset).trans ((measureReal_union_le _ _).trans
    (by have h1 := h.measure_ge_le hu
        have h2 := h.neg.measure_ge_le hu
        simpa only [Pi.neg_apply] using (add_le_add h1 h2).trans_eq (by ring)))

private lemma exponential_test_bound (b : ι → ℝ) (c : ι → ℝ≥0)
    (_hc : ∀ i, 0 < c i) {R : ℝ} (hR : 1 ≤ R) (i : ι) :
    ‖Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ)))‖ ≤
      Real.exp (-(b i) ^ 2 / (2 * (c i : ℝ))) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  nlinarith [sq_nonneg (b i), mul_le_mul_of_nonneg_right hR2 (sq_nonneg (b i))]

/-- Exponentially summable test tails vanish after a common dilation. -/
theorem tendsto_tsum_subgaussian_tails (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (c : ι → ℝ≥0) (hc : ∀ i, 0 < c i)
    (hsum : Summable (fun i ↦ Real.exp (-(b i) ^ 2 / (2 * (c i : ℝ))))) :
    Tendsto (fun R : ℝ ↦ ∑' i, Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ))))
      atTop (𝓝 0) := by
  have hpoint (i : ι) : Tendsto
      (fun R : ℝ ↦ Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ)))) atTop (𝓝 0) := by
    have hbi := hb i
    have hci : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc i
    have hpos : 0 < (b i) ^ 2 / (2 * (c i : ℝ)) := by positivity
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_mul_const hpos)
    convert ht using 1
    ext R
    congr 1
    ring
  simpa using tendsto_tsum_of_dominated_convergence hsum hpoint
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR i ↦ exponential_test_bound b c hc hR i)

/-- Compact test balls and exponentially summable proxies give tight normalized laws. -/
theorem tight_normalized_of_subgaussian_tests
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hcompact : ∀ R : ℝ, 0 < R → IsCompact (testBall L b R))
    (c : ι → ℝ≥0) (hc : ∀ i, 0 < c i)
    (hsub : ∀ i, HasSubgaussianMGF (L i ∘ X 0) (c i) μ)
    (hsum : Summable (fun i ↦ Real.exp (-(b i) ^ 2 / (2 * (c i : ℝ))))) :
    IsTightMeasureSet (Set.range (fun n ↦ μ.map (normalized X n))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  have ht : Tendsto (fun R : ℝ ↦ 2 * ∑' i,
      Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_tsum_subgaussian_tails b hb c hc hsum).const_mul 2
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds hη'))).exists
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsR : Summable (fun i ↦ Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ)))) :=
    hsum.of_norm_bounded (fun i ↦ exponential_test_bound b c hc hR i)
  have hclosed : IsClosed (testBall L b R) := by
    have he : testBall L b R = ⋂ i, {x | ‖L i x‖ ≤ R * b i} := by
      ext x
      simp [testBall]
    rw [he]
    exact isClosed_iInter (fun i ↦ isClosed_le (L i).continuous.norm continuous_const)
  refine ⟨testBall L b R, hcompact R hRpos, ?_⟩
  rintro ν ⟨n, rfl⟩
  rw [Measure.map_apply_of_aemeasurable
    (aemeasurable_normalized (fun j ↦ (hident j).aemeasurable_fst) n)
    hclosed.measurableSet.compl]
  have hset : normalized X n ⁻¹' (testBall L b R)ᶜ =
      ⋃ i, {ω | R * b i < ‖L i (normalized X n ω)‖} := by
    ext ω
    simp [testBall, not_forall, not_le]
  rw [hset]
  have hbound (i : ι) : μ {ω | R * b i < ‖L i (normalized X n ω)‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(R * b i) ^ 2 / (2 * (c i : ℝ)))) :=
    subgaussian_norm_tail
      (subgaussian_normalized_projection X μ hindep hident (L i) (c i) (hsub i) n)
      (le_of_lt (mul_pos hRpos (hb i)))
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hbound).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) (hsR.mul_left 2), tsum_mul_left]
  exact (ENNReal.ofReal_le_ofReal htail.le).trans (by simpa using hηε.le)

/-- Functional Gaussian convergence from exponentially summable sub-Gaussian
proxies for initial grid evaluations and successive grid increments. -/
theorem exists_gaussian_limit_of_subgaussian_grid
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [SecondCountableTopology C(T, ℝ)]
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n ↦ g n t) atTop (𝓝 t))
    (a : ℕ → ℝ) (ha : Summable a) (hapos : ∀ n, 0 < a n)
    (c : GridIndex g → ℝ≥0) (hc : ∀ i, 0 < c i)
    (hsub : ∀ i, HasSubgaussianMGF (gridTest g i ∘ X 0) (c i) μ)
    (hsum : Summable (fun i : GridIndex g ↦
      Real.exp (-(gridWeight g a i) ^ 2 / (2 * (c i : ℝ))))) :
    ∃ Q : ProbabilityMeasure C(T, ℝ),
      TendstoInDistribution (normalized X) atTop id (fun _ ↦ μ) (Q : Measure C(T, ℝ)) ∧
      ∀ L : C(T, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  let : Countable (GridIndex g) := gridIndex_countable g hfin
  have hb : ∀ i, 0 < gridWeight g a i := by
    intro i
    cases i with
    | inl t => exact zero_lt_one
    | inr e => exact hapos e.1
  apply exists_gaussian_limit_of_tight X μ hLp hcenter hindep hident
  exact tight_normalized_of_subgaussian_tests X μ hindep hident
    (gridTest g) (gridWeight g a) hb
    (fun R _ ↦ isCompact_gridTestBall g hfin hg a ha R) c hc hsub hsum

end MathEconLib.Statistics.EmpiricalProcess
