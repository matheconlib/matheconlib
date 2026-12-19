/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.CountableTests
public import MathEconLib.Statistics.EmpiricalProcess.GridCompact
public import MathEconLib.Statistics.EmpiricalProcess.Projection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Functional central limit theorem from finite grids

Initial grid evaluations and successive grid increments form a countable family
of linear tests. Summable scaled second moments give tightness. Summable grid
increment bounds make the simultaneous test balls compact in the uniform norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace MathEconLib.Statistics.EmpiricalProcess

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- Initial grid nodes and edges between consecutive finite grids. -/
def GridIndex (g : ℕ → T → T) :=
  Set.range (g 0) ⊕ (Σ n : ℕ, Set.range (fun t ↦ (g (n + 1) t, g n t)))

omit [TopologicalSpace T] [CompactSpace T] in
/-- Finite grids have countably many initial nodes and successive edges. -/
theorem gridIndex_countable (g : ℕ → T → T)
    (hfin : ∀ n, (Set.range (g n)).Finite) : Countable (GridIndex g) := by
  let : Finite (Set.range (g 0)) := (hfin 0).to_subtype
  have hedges (n : ℕ) : (Set.range (fun t ↦ (g (n + 1) t, g n t))).Finite :=
    ((hfin (n + 1)).prod (hfin n)).subset (by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_range_self t, mem_range_self t⟩)
  let : ∀ n : ℕ, Finite (Set.range (fun t ↦ (g (n + 1) t, g n t))) :=
    fun n ↦ (hedges n).to_subtype
  unfold GridIndex
  infer_instance

/-- Evaluation at initial nodes and evaluation differences along grid edges. -/
def gridTest (g : ℕ → T → T) : GridIndex g → C(T, ℝ) →L[ℝ] ℝ
  | .inl t => ContinuousMap.evalCLM ℝ t.val
  | .inr e => ContinuousMap.evalCLM ℝ e.2.val.1 - ContinuousMap.evalCLM ℝ e.2.val.2

/-- Initial nodes have unit gauge; edges at level n have gauge a n. -/
def gridWeight (g : ℕ → T → T) (a : ℕ → ℝ) : GridIndex g → ℝ
  | .inl _ => 1
  | .inr e => a e.1

/-- Summable grid increments make every simultaneous test ball compact. -/
theorem isCompact_gridTestBall (g : ℕ → T → T)
    (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n ↦ g n t) atTop (𝓝 t))
    (a : ℕ → ℝ) (ha : Summable a) (R : ℝ) :
    IsCompact (testBall (gridTest g) (gridWeight g a) R) := by
  have hclosed : IsClosed (testBall (gridTest g) (gridWeight g a) R) := by
    have he : testBall (gridTest g) (gridWeight g a) R =
        ⋂ i, {f | ‖gridTest g i f‖ ≤ R * gridWeight g a i} := by
      ext f
      simp [testBall]
    rw [he]
    exact isClosed_iInter (fun i ↦ isClosed_le (gridTest g i).continuous.norm continuous_const)
  apply isCompact_of_grid_bounds _ hclosed g hfin hg
    (fun n ↦ R * a n) (ha.mul_left R) R
  · intro f hf t
    simpa [gridTest, gridWeight] using hf (.inl ⟨g 0 t, mem_range_self t⟩)
  · intro f hf n t
    simpa [gridTest, gridWeight] using
      hf (.inr ⟨n, ⟨(g (n + 1) t, g n t), mem_range_self t⟩⟩)

/-- A functional CLT for centered iid continuous paths from summable scaled
second moments of initial evaluations and successive finite-grid increments. -/
theorem exists_gaussian_limit_of_grid_energy
    {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology C(T, ℝ)]
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n ↦ g n t) atTop (𝓝 t))
    (a : ℕ → ℝ) (ha : Summable a) (hapos : ∀ n, 0 < a n)
    (hsum : Summable (fun i : GridIndex g ↦
      (∫ ω, ‖gridTest g i (X 0 ω)‖ ^ 2 ∂μ) / (gridWeight g a i) ^ 2)) :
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
  exact tight_normalized_of_countable_tests X μ hLp hcenter hindep hident
    (gridTest g) (gridWeight g a) hb
    (fun R _ ↦ isCompact_gridTestBall g hfin hg a ha R) hsum

end MathEconLib.Statistics.EmpiricalProcess
