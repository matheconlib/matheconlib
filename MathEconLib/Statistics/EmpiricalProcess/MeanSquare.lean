/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Centered
public import MathEconLib.Statistics.EmpiricalProcess.GridEnergy
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance

/-!
# An empirical CLT from one observation's increments

The inputs separate probability from geometry. A variance bound compares a
pair of parameter values using one draw. A deterministic grid bound controls
the sum of squared distances across distinct child-parent edges. Neither input
mentions the sample process or its limiting law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] [CompactSpace T]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → C(T, ℝ)}

/-- Centering converts a raw increment into a mean-zero increment of exactly
the right variance. -/
theorem centered_increment_sq (hLp : MemLp (X 0) 2 μ) (s t : T) :
    (∫ ω, ‖center X μ 0 ω s - center X μ 0 ω t‖ ^ 2 ∂μ) =
      Var[fun ω => X 0 ω s - X 0 ω t; μ] := by
  let L : C(T, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s - ContinuousMap.evalCLM ℝ t
  change (∫ ω, ‖L (center X μ 0 ω)‖ ^ 2 ∂μ) = Var[L ∘ X 0; μ]
  rw [variance_eq_integral (L.comp_memLp' hLp).aemeasurable]
  simp only [center, map_sub, Function.comp_apply, Real.norm_eq_abs, sq_abs,
    L.integral_comp_comm (hLp.integrable (by norm_num))]

/-- Convert a mean-square Lipschitz bound and the geometry of a grid into
the required single-observation energy bound. Only distinct edges count. -/
theorem edgeEnergy_le_of_variance (hLp : MemLp (X 0) 2 μ)
    {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ s t, Var[fun ω => X 0 ω s - X 0 ω t; μ] ≤ B * dist s t ^ 2)
    (g : ℕ → T → T) (hfin : ∀ n, (range (g n)).Finite) (n : ℕ)
    {d : ℝ} (hd : (∑' e : range (fun t => (g (n + 1) t, g n t)),
      dist e.val.1 e.val.2 ^ 2) ≤ d) :
    edgeEnergy g (center X μ) μ n ≤ B * d := by
  have he : (range (fun t => (g (n + 1) t, g n t))).Finite :=
    ((hfin (n + 1)).prod (hfin n)).subset (by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_range_self t, mem_range_self t⟩)
  let := he.fintype
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hb)
  rw [edgeEnergy, tsum_fintype, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    (centered_increment_sq hLp e.val.1 e.val.2).le.trans (hv _ _)

/-- Functional weak convergence on a compact metric space. The variance
condition concerns stochastic fluctuations, so a deterministic mean function
can have a weaker modulus of continuity. -/
theorem empirical_clt_of_increment_variance
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hi : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ s t, Var[fun ω => X 0 ω s - X 0 ω t; μ] ≤ B * dist s t ^ 2)
    (g : ℕ → T → T) (hfin : ∀ n, (range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeo : ∀ n, (∑' e : range (fun t => (g (n + 1) t, g n t)),
      dist e.val.1 e.val.2 ^ 2) ≤ C * ρ ^ n) :
    ∃ Q : ProbabilityMeasure C(T, ℝ),
      TendstoInDistribution (empirical X μ) atTop id (fun _ => μ) (Q : Measure C(T, ℝ)) ∧
      ∀ L : C(T, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  obtain ⟨hL, hm, hi', hd'⟩ := centered_iid hLp hi hid
  have henergy (n : ℕ) : edgeEnergy g (center X μ) μ n ≤ (B * C) * ρ ^ n := by
    rw [mul_assoc]
    exact edgeEnergy_le_of_variance hLp hb hv g hfin n (hgeo n)
  obtain ⟨Q, hQ, hproj⟩ := exists_gaussian_limit_of_geometric_energy (center X μ) μ
    hL hm hi' hd' g hfin hg hρ0 hρ1 henergy
  exact ⟨Q, hQ, fun L => (hproj L).trans (projectedGaussian_center hLp L)⟩

/-- An observable sufficient condition uses a square-integrable envelope for
the Lipschitz constants of the individual paths. -/
theorem variance_increment_of_envelope (hLp : MemLp (X 0) 2 μ)
    {D : Ω → ℝ} (hD : MemLp D 2 μ)
    (hl : ∀ s t, ∀ᵐ ω ∂μ, ‖X 0 ω s - X 0 ω t‖ ≤ D ω * dist s t) (s t : T) :
    Var[fun ω => X 0 ω s - X 0 ω t; μ] ≤ (∫ ω, D ω ^ 2 ∂μ) * dist s t ^ 2 := by
  let L : C(T, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s - ContinuousMap.evalCLM ℝ t
  have hL := L.comp_memLp' hLp
  refine (variance_le_expectation_sq hL.aestronglyMeasurable).trans ?_
  rw [← integral_mul_const]
  apply integral_mono_ae hL.integrable_sq (hD.integrable_sq.mul_const _)
  filter_upwards [hl s t] with ω hω
  change (X 0 ω s - X 0 ω t) ^ 2 ≤ D ω ^ 2 * dist s t ^ 2
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hω 2

end MathEconLib.Statistics.EmpiricalProcess
