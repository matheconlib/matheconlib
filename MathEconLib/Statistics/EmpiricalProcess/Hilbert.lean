/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.CompactApproximation
public import MathEconLib.Statistics.EmpiricalProcess.FiniteApproximation
public import MathEconLib.Statistics.EmpiricalProcess.Projection
public import MathEconLib.Statistics.EmpiricalProcess.ContinuousPaths
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The empirical central limit theorem in a separable real Hilbert space

One finite-dimensional projection approximates every sample size at once.
The residual is centered and independent across observations, so the second
moment of its normalized sum is bounded by the second moment of one residual.
This proves tightness and constructs the limiting law from scalar projections.
The final result transports this law to a continuum of moments in the sup norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ENNReal NNReal

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → H}

omit [SecondCountableTopology H] in
/-- A one-observation second-moment check gives a tail bound uniform in sample size. -/
theorem normalized_tail_le
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {r η : ℝ} (hr : 0 < r) (hsmall : (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) ≤ r ^ 2 * η) (n : ℕ) :
    μ {ω | r < ‖normalized X n ω‖} ≤ ENNReal.ofReal η := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => sq_nonneg ‖normalized X n ω‖)
    (integrable_normalized_sq hLp hd n) (r ^ 2)
  have hp := (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    (h.trans ((integral_normalized_sq_le hLp hi hd hcenter n).trans hsmall))
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measureReal_mono ?_) hp
  exact fun ω hω => pow_le_pow_left₀ hr.le (le_of_lt hω) 2

/-- Tightness follows from the single-observation assumptions, even in infinite
dimension. A uniform bound on the norm alone would not suffice. -/
theorem tight_normalized_hilbert
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    IsTightMeasureSet (range (fun n => μ.map (normalized X n))) := by
  apply tight_of_compact_approximation
  intro r hr η hη
  let δ := (η : ℝ) / 2
  have hδ : 0 < δ := half_pos (show 0 < (η : ℝ) from hη)
  obtain ⟨V, hV, hsmall⟩ := exists_finite_residual_lt hLp (mul_pos (sq_pos_of_pos hr) hδ)
  let A := residual V
  let C := ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ
  let R := Real.sqrt (C / δ) + 1
  have hR : 0 < R := by unfold R; positivity
  have hC : C ≤ R ^ 2 * δ := by
    rw [← div_le_iff₀ hδ]
    have hC0 : 0 ≤ C := integral_nonneg (fun ω => sq_nonneg ‖X 0 ω‖)
    exact (Real.sq_sqrt (div_nonneg hC0 hδ.le)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_right zero_le_one) 2)
  let S := {x : H | ‖x‖ ≤ R ∧ ‖A x‖ ≤ r}
  let K := (fun y : V => (y : H)) '' closedBall (0 : V) R
  refine ⟨S, K, (isCompact_closedBall _ _).image continuous_subtype_val, ?_, ?_⟩
  · intro x hx
    refine ⟨V.starProjection x, ⟨V.orthogonalProjectionOnto x, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (V.norm_orthogonalProjectionOnto_apply_le x).trans hx.1
    · rw [dist_eq_norm]
      exact hx.2
  · rintro _ ⟨n, rfl⟩
    have hgood : MeasurableSet S :=
      (measurableSet_le measurable_id.norm measurable_const).inter
        (measurableSet_le A.continuous.measurable.norm measurable_const)
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_normalized (fun i => (hd i).aemeasurable_fst) n) hgood.compl]
    let Y (i : ℕ) := A ∘ X i
    have hY : ∫ ω, Y 0 ω ∂μ = 0 := by
      change ∫ ω, A (X 0 ω) ∂μ = 0
      rw [A.integral_comp_comm (hLp.integrable (by norm_num)), hcenter, map_zero]
    have ht : μ {ω | r < ‖normalized Y n ω‖} ≤ ENNReal.ofReal δ :=
      normalized_tail_le (A.comp_memLp' hLp) hY
        (hi.comp (fun _ => A) (fun _ => A.continuous.measurable))
        (fun i => (hd i).comp A.continuous.measurable) hr hsmall.le n
    have hb := normalized_tail_le hLp hcenter hi hd hR hC n
    have sub : normalized X n ⁻¹' Sᶜ ⊆
        {ω | R < ‖normalized X n ω‖} ∪ {ω | r < ‖normalized Y n ω‖} := by
      intro ω hω
      by_cases hx : ‖normalized X n ω‖ ≤ R
      · right
        change r < ‖normalized (fun i ω => A (X i ω)) n ω‖
        rw [normalized_operator]
        exact lt_of_not_ge fun ha => hω ⟨hx, ha⟩
      · exact Or.inl (lt_of_not_ge hx)
    refine (measure_mono sub).trans ((measure_union_le _ _).trans
      ((add_le_add hb ht).trans ?_))
    rw [← ENNReal.ofReal_add hδ.le hδ.le, show δ + δ = (η : ℝ) from add_halves _]
    simp

/-- The Hilbert-space central limit theorem. The conclusion both constructs
the limit and identifies every linear projection, including degenerate ones. -/
theorem exists_gaussian_limit_hilbert (X : ℕ → Ω → H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∃ Q : ProbabilityMeasure H,
      TendstoInDistribution (normalized X) atTop id (fun _ => μ) (Q : Measure H) ∧
      ∀ L : H →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L :=
  exists_gaussian_limit_of_tight X μ hLp hcenter hi hd
    (tight_normalized_hilbert hLp hcenter hi hd)

/-- Functional CLT for continuous linear scores on a compact parameter space.
The covariance is specified by the variances of all linear contrasts. -/
theorem exists_gaussian_limit_paths {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (X : ℕ → Ω → H) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (k : C(T, H →L[ℝ] ℝ)) :
    ∃ Q : ProbabilityMeasure H,
      TendstoInDistribution (normalized (fun i ω => pathOperator k (X i ω)))
        atTop (pathOperator k) (fun _ => μ) (Q : Measure H) ∧
      ∀ L : C(T, ℝ) →L[ℝ] ℝ,
        (Q.map (pathOperator k)).map L = projectedGaussian X μ (L.comp (pathOperator k)) := by
  obtain ⟨Q, hQ, hproj⟩ := exists_gaussian_limit_hilbert X μ hLp hcenter hi hd
  exact ⟨Q, tendstoInDistribution_normalized_paths k hQ,
    operator_projection_law Q _ hproj (pathOperator k)⟩

end MathEconLib.Statistics.EmpiricalProcess
