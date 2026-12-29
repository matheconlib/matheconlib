/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.SecondMoment
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import MathEconLib.ForMathlib.ProbabilityMeasure.Map

/-!
# Continuous-path images of normalized sums

A continuous linear operator commutes with normalized sums and transports weak
convergence. A continuous family of linear functionals on a compact parameter
space supplies such an operator into the continuous paths with the uniform norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [MeasurableSpace Ω] in
/-- Applying a continuous linear operator commutes with square-root normalization. -/
lemma normalized_operator (A : E →L[ℝ] F) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    normalized (fun i ω ↦ A (X i ω)) n ω = A (normalized X n ω) := by
  simp [normalized, map_sum]

/-- The continuous mapping theorem applied to the actual normalized transformed sums.
Neither completeness nor separability is needed for this transport step. -/
theorem tendstoInDistribution_normalized_operator
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure E} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → E} (A : E →L[ℝ] F)
    (h : TendstoInDistribution (normalized X) atTop id (fun _ ↦ μ) Q) :
    TendstoInDistribution (normalized (fun i ω ↦ A (X i ω))) atTop A (fun _ ↦ μ) Q := by
  simpa only [Function.comp_def, id_eq, ← normalized_operator] using
    h.continuous_comp A.continuous

/-- Exact projected-law identity for a linear image of a probability law. -/
lemma map_operator_projection [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (Q : ProbabilityMeasure E) (A : E →L[ℝ] F) (L : F →L[ℝ] ℝ) :
    (Q.map A).map L = Q.map (L.comp A) :=
  ProbabilityMeasure.map_map L.continuous.measurable A.continuous.measurable

/-- Prescribed scalar laws are preserved through composition with an operator.
In particular, Gaussian scalar laws remain Gaussian after every linear contrast. -/
lemma operator_projection_law [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (Q : ProbabilityMeasure E) (laws : (E →L[ℝ] ℝ) → ProbabilityMeasure ℝ)
    (hQ : ∀ L : E →L[ℝ] ℝ, Q.map L = laws L) (A : E →L[ℝ] F) (L : F →L[ℝ] ℝ) :
    (Q.map A).map L = laws (L.comp A) := by
  rw [map_operator_projection, hQ]

section Paths
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- A continuous family of linear functionals defines a uniform-norm continuous
linear operator into the continuous paths. -/
def pathOperator (k : C(T, E →L[ℝ] ℝ)) : E →L[ℝ] C(T, ℝ) where
  toFun x := ⟨fun t ↦ k t x, by fun_prop⟩
  map_add' x y := by ext t; exact (k t).map_add x y
  map_smul' r x := by ext t; exact (k t).map_smul r x
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun p : E × T ↦ k p.2 p.1)
    fun_prop)

omit [CompactSpace T] in
@[simp] lemma pathOperator_apply (k : C(T, E →L[ℝ] ℝ)) (x : E) (t : T) :
    pathOperator k x t = k t x := rfl

/-- The resulting functional convergence is in the topology of the uniform norm. -/
theorem tendstoInDistribution_normalized_paths
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure E} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → E} (k : C(T, E →L[ℝ] ℝ))
    (h : TendstoInDistribution (normalized X) atTop id (fun _ ↦ μ) Q) :
    TendstoInDistribution (normalized (fun i ω ↦ pathOperator k (X i ω)))
      atTop (pathOperator k) (fun _ ↦ μ) Q :=
  tendstoInDistribution_normalized_operator (pathOperator k) h

/-- Any finite weighted contrast of path evaluations is continuous and linear. -/
def pathContrast {ι : Type*} (s : Finset ι) (w : ι → ℝ) (t : ι → T) :
    C(T, ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ s, w i • ContinuousMap.evalCLM ℝ (t i)

omit [CompactSpace T] in
@[simp] lemma pathContrast_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (t : ι → T) (f : C(T, ℝ)) :
    pathContrast s w t f = ∑ i ∈ s, w i * f (t i) := by
  simp [pathContrast]

omit [CompactSpace T] in
/-- The underlying linear functional of a finite path contrast. -/
lemma pathContrast_comp_pathOperator {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (t : ι → T) (k : C(T, E →L[ℝ] ℝ)) :
    (pathContrast s w t).comp (pathOperator k) = ∑ i ∈ s, w i • k (t i) := by
  ext x
  simp [pathContrast_apply]

/-- Exact law of each finite contrast of the limiting paths. -/
theorem pathContrast_law [MeasurableSpace E] [BorelSpace E]
    (Q : ProbabilityMeasure E) (laws : (E →L[ℝ] ℝ) → ProbabilityMeasure ℝ)
    (hQ : ∀ L : E →L[ℝ] ℝ, Q.map L = laws L) (k : C(T, E →L[ℝ] ℝ))
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (t : ι → T) :
    (Q.map (pathOperator k)).map (pathContrast s w t) =
      laws (∑ i ∈ s, w i • k (t i)) := by
  rw [operator_projection_law Q laws hQ, pathContrast_comp_pathOperator]

end Paths
end MathEconLib.Statistics.EmpiricalProcess
