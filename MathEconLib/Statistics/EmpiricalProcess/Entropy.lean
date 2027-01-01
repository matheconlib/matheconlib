/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.SubGaussian
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Entropy weights for sub-Gaussian grid limits

The logarithm of the number of distinct edges enters the increment gauge.
A summable entropy gauge makes the exponential test tails summable.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal

namespace MathEconLib.Statistics.EmpiricalProcess

/-- Number of distinct consecutive-grid edges at one level. -/
def gridEdgeCount {T : Type*} (g : ℕ → T → T) (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun t => (g (n + 1) t, g n t)))

/-- An entropy gauge with an additional summable-tail allowance at each level. -/
def gridEntropyWeight {T : Type*} (g : ℕ → T → T) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * v n * (Real.log ((gridEdgeCount g n : ℝ) + 1) + (n : ℝ) + 1))

lemma gridEntropyWeight_pos {T : Type*} (g : ℕ → T → T) (v : ℕ → ℝ)
    (hv : ∀ n, 0 < v n) (n : ℕ) : 0 < gridEntropyWeight g v n := by
  apply Real.sqrt_pos.mpr
  have hlog : 0 ≤ Real.log ((gridEdgeCount g n : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact mul_pos (mul_pos (by norm_num) (hv n)) (by positivity)

private lemma entropy_exp_bound (N n : ℕ) (v c : ℝ)
    (hv : 0 < v) (hc : 0 < c) (hcv : c ≤ v) :
    Real.exp (-(Real.sqrt (2 * v * (Real.log ((N : ℝ) + 1) + (n : ℝ) + 1))) ^ 2 /
      (2 * c)) ≤ Real.exp (-((n : ℝ) + 1)) / ((N : ℝ) + 1) := by
  have hlog : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hr : 0 ≤ Real.log ((N : ℝ) + 1) + (n : ℝ) + 1 := by positivity
  calc
    _ ≤ Real.exp (-(Real.log ((N : ℝ) + 1) + (n : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity : 0 < 2 * c)).2
      rw [Real.sq_sqrt (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hcv hr
      nlinarith
    _ = _ := by
      rw [show -(Real.log ((N : ℝ) + 1) + (n : ℝ) + 1) =
        -Real.log ((N : ℝ) + 1) + -((n : ℝ) + 1) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : 0 < (N : ℝ) + 1)]
      ring

/-- The entropy gauge controls all scaled exponential tails. Initial-grid
proxies require no uniform bound because that grid is finite. -/
theorem summable_grid_subgaussian_tails_of_entropy
    {T : Type*} (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (c : GridIndex g → ℝ≥0) (hc : ∀ i, 0 < c i)
    (v : ℕ → ℝ) (hv : ∀ n, 0 < v n)
    (hproxy : ∀ n (e : Set.range (fun t => (g (n + 1) t, g n t))),
      (c (.inr ⟨n, e⟩) : ℝ) ≤ v n) :
    Summable (fun i : GridIndex g =>
      Real.exp (-(gridWeight g (gridEntropyWeight g v) i) ^ 2 / (2 * (c i : ℝ)))) := by
  have hedges (n : ℕ) : (Set.range (fun t => (g (n + 1) t, g n t))).Finite :=
    ((hfin (n + 1)).prod (hfin n)).subset (by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_range_self t, mem_range_self t⟩)
  have hlevel (n : ℕ) :
      (∑' e : Set.range (fun t => (g (n + 1) t, g n t)),
        Real.exp (-(gridEntropyWeight g v n) ^ 2 / (2 * (c (.inr ⟨n, e⟩) : ℝ)))) ≤
      Real.exp (-(n : ℝ)) := by
    let : Fintype (Set.range (fun t => (g (n + 1) t, g n t))) := (hedges n).fintype
    have hpoint (e : Set.range (fun t => (g (n + 1) t, g n t))) :
        Real.exp (-(gridEntropyWeight g v n) ^ 2 / (2 * (c (.inr ⟨n, e⟩) : ℝ))) ≤
          Real.exp (-((n : ℝ) + 1)) / ((gridEdgeCount g n : ℝ) + 1) :=
      entropy_exp_bound (gridEdgeCount g n) n (v n) _ (hv n)
        (by exact_mod_cast hc (.inr ⟨n, e⟩)) (hproxy n e)
    calc
      _ ≤ (gridEdgeCount g n : ℝ) *
          (Real.exp (-((n : ℝ) + 1)) / ((gridEdgeCount g n : ℝ) + 1)) := by
        rw [tsum_fintype]
        calc
          _ ≤ ∑ _e : Set.range (fun t => (g (n + 1) t, g n t)),
              Real.exp (-((n : ℝ) + 1)) / ((gridEdgeCount g n : ℝ) + 1) :=
            Finset.sum_le_sum (fun e _ => hpoint e)
          _ = _ := by simp [gridEdgeCount, Nat.card_eq_fintype_card]
      _ ≤ Real.exp (-((n : ℝ) + 1)) := by
        have hr : (gridEdgeCount g n : ℝ) / ((gridEdgeCount g n : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        calc
          _ = ((gridEdgeCount g n : ℝ) / ((gridEdgeCount g n : ℝ) + 1)) *
              Real.exp (-((n : ℝ) + 1)) := by ring
          _ ≤ 1 * Real.exp (-((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
          _ = _ := one_mul _
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsigma : Summable
      (fun e : Σ n : ℕ, Set.range (fun t => (g (n + 1) t, g n t)) =>
        Real.exp (-(gridEntropyWeight g v e.1) ^ 2 / (2 * (c (.inr e) : ℝ)))) := by
    apply (summable_sigma_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
    constructor
    · intro n
      let : Fintype (Set.range (fun t => (g (n + 1) t, g n t))) := (hedges n).fintype
      exact (hasSum_fintype _).summable
    · exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => (Real.exp_pos _).le))
        hlevel Real.summable_exp_neg_nat
  apply Summable.sum
  · let : Fintype (Set.range (g 0)) := (hfin 0).fintype
    exact (hasSum_fintype _).summable
  · change Summable (fun e : Σ n : ℕ, Set.range (fun t => (g (n + 1) t, g n t)) =>
        Real.exp (-(gridWeight g (gridEntropyWeight g v) (.inr e)) ^ 2 /
          (2 * (c (.inr e) : ℝ))))
    simpa only [gridWeight] using hsigma

/-- A functional Gaussian limit from summable entropy gauges and observation-level
sub-Gaussian proxies. No tightness or limiting law is assumed. -/
theorem exists_gaussian_limit_of_grid_entropy
    {T Ω : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace Ω]
    [SecondCountableTopology C(T, ℝ)]
    (X : ℕ → Ω → C(T, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    (c : GridIndex g → ℝ≥0) (hc : ∀ i, 0 < c i)
    (hsub : ∀ i, HasSubgaussianMGF (gridTest g i ∘ X 0) (c i) μ)
    (v : ℕ → ℝ) (hv : ∀ n, 0 < v n)
    (hproxy : ∀ n (e : Set.range (fun t => (g (n + 1) t, g n t))),
      (c (.inr ⟨n, e⟩) : ℝ) ≤ v n)
    (hentropy : Summable (gridEntropyWeight g v)) :
    ∃ Q : ProbabilityMeasure C(T, ℝ),
      TendstoInDistribution (normalized X) atTop id (fun _ => μ) (Q : Measure C(T, ℝ)) ∧
      ∀ L : C(T, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  exact exists_gaussian_limit_of_subgaussian_grid X μ hLp hcenter hindep hident
    g hfin hg (gridEntropyWeight g v) hentropy (gridEntropyWeight_pos g v hv) c hc hsub
    (summable_grid_subgaussian_tails_of_entropy g hfin c hc v hv hproxy)

end MathEconLib.Statistics.EmpiricalProcess
