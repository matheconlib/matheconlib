/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Grid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Positivity

/-! # Geometric observation-level grid energy

Geometric decay of total second moments on consecutive-grid edges supplies
summable positive increment bounds and summable scaled test moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace MathEconLib.Statistics.EmpiricalProcess

variable {T Ω : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace Ω]

/-- Total second moment of distinct consecutive-grid edges for one observation. -/
def edgeEnergy (g : ℕ → T → T) (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  ∑' e : Set.range (fun t => (g (n + 1) t, g n t)),
    ∫ ω, ‖X 0 ω e.val.1 - X 0 ω e.val.2‖ ^ 2 ∂μ

omit [CompactSpace T] in
/-- Geometric edge-energy decay supplies the positive summable grid gauges
and summable scaled moments required by the grid functional CLT. -/
theorem exists_summable_grid_weights_of_geometric_energy
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω)
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (henergy : ∀ n, edgeEnergy g X μ n ≤ C * ρ ^ n) :
    ∃ a : ℕ → ℝ, Summable a ∧ (∀ n, 0 < a n) ∧
      Summable (fun i : GridIndex g =>
        (∫ ω, ‖gridTest g i (X 0 ω)‖ ^ 2 ∂μ) / (gridWeight g a i) ^ 2) := by
  have hsqrt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  obtain ⟨s, hslo, hs1⟩ := exists_between hsqrt
  have hs0 : 0 < s := (Real.sqrt_nonneg ρ).trans_lt hslo
  have hratio0 : 0 ≤ ρ / s ^ 2 := div_nonneg hρ0 (sq_nonneg _)
  have hratio1 : ρ / s ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hs0)]
    exact Real.lt_sq_of_sqrt_lt hslo
  have hlevels : Summable (fun n => edgeEnergy g X μ n / (s ^ n) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => by
      exact div_nonneg (tsum_nonneg (fun e => integral_nonneg (fun ω => sq_nonneg _)))
        (sq_nonneg _))
      (fun n => ?_)
      ((summable_geometric_of_lt_one hratio0 hratio1).mul_left C)
    calc
      edgeEnergy g X μ n / (s ^ n) ^ 2 ≤ (C * ρ ^ n) / (s ^ n) ^ 2 :=
        div_le_div_of_nonneg_right (henergy n) (sq_nonneg _)
      _ = C * (ρ / s ^ 2) ^ n := by
        simp only [div_pow, mul_div_assoc, ← pow_mul, Nat.mul_comm n 2]
  refine ⟨fun n => s ^ n, summable_geometric_of_lt_one hs0.le hs1,
    fun n => pow_pos hs0 n, ?_⟩
  have hedges (n : ℕ) : (Set.range (fun t => (g (n + 1) t, g n t))).Finite :=
    ((hfin (n + 1)).prod (hfin n)).subset (by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_range_self t, mem_range_self t⟩)
  have hscaled : Summable (fun e : Σ n : ℕ, Set.range (fun t => (g (n + 1) t, g n t)) =>
      (∫ ω, ‖X 0 ω e.2.val.1 - X 0 ω e.2.val.2‖ ^ 2 ∂μ) / (s ^ e.1) ^ 2) := by
    apply (summable_sigma_of_nonneg (fun e => by positivity)).mpr
    constructor
    · intro n
      let : Fintype (Set.range (fun t => (g (n + 1) t, g n t))) := (hedges n).fintype
      exact (hasSum_fintype _).summable
    · simpa only [tsum_div_const, edgeEnergy] using hlevels
  apply Summable.sum
  · let : Fintype (Set.range (g 0)) := (hfin 0).fintype
    exact (hasSum_fintype _).summable
  · change Summable (fun e : Σ n : ℕ, Set.range (fun t => (g (n + 1) t, g n t)) =>
        (∫ ω, ‖gridTest g (.inr e) (X 0 ω)‖ ^ 2 ∂μ) /
          (gridWeight g (fun n => s ^ n) (.inr e)) ^ 2)
    simpa [gridTest, gridWeight] using hscaled

/-- Functional CLT from a geometric bound on the total edge energy of one
observation. No tightness or limiting Gaussian law is assumed. -/
theorem exists_gaussian_limit_of_geometric_energy
    [SecondCountableTopology C(T, ℝ)]
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (henergy : ∀ n, edgeEnergy g X μ n ≤ C * ρ ^ n) :
    ∃ Q : ProbabilityMeasure C(T, ℝ),
      TendstoInDistribution (normalized X) atTop id (fun _ => μ) (Q : Measure C(T, ℝ)) ∧
      ∀ L : C(T, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  obtain ⟨a, ha, hapos, hsum⟩ :=
    exists_summable_grid_weights_of_geometric_energy g hfin X μ hρ0 hρ1 henergy
  exact exists_gaussian_limit_of_grid_energy X μ hLp hcenter hindep hident g hfin hg
    a ha hapos hsum

end MathEconLib.Statistics.EmpiricalProcess
