/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Second moments of normalized Hilbert-space sums -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The square-root normalized sum, with value zero at sample size zero. -/
def normalized (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω

lemma aemeasurable_normalized [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) :
    AEMeasurable (normalized X n) μ := by
  have hs : ∀ n, AEMeasurable (fun ω => ∑ i ∈ Finset.range n, X i ω) μ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hX n)
  exact (hs n).const_smul _

lemma memLp_normalized {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ) (n : ℕ) : MemLp (normalized X n) 2 μ := by
  have hs : ∀ n, MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 μ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hX n)
  exact (hs n).const_smul _

lemma integrable_normalized_sq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} (hLp : MemLp (X 0) 2 μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) :
    Integrable (fun ω => ‖normalized X n ω‖ ^ 2) μ :=
  (memLp_normalized (fun i => (hid i).symm.memLp_snd hLp) n).norm.integrable_sq

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → H}

/-- Orthogonality in expectation gives the exact second moment of a finite sum. -/
lemma integral_sum_sq (hLp : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (n : ℕ) :
    (∫ ω, ‖∑ i ∈ Finset.range n, X i ω‖ ^ 2 ∂μ) =
      (n : ℝ) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ := by
  have hLp' : ∀ i, MemLp (X i) 2 μ := fun i => (hid i).symm.memLp_snd hLp
  have hi : ∀ i, Integrable (X i) μ := fun i => (hLp' i).integrable (by norm_num)
  have hcross : ∀ i j, Integrable (fun ω => inner ℝ (X i ω) (X j ω)) μ := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [real_inner_self_eq_norm_sq] using (hLp' i).norm.integrable_sq
    · exact (hind.indepFun hij).integrable_bilin (hi i) (hi j) (innerSL ℝ)
  have hc : ∀ i j, (∫ ω, inner ℝ (X i ω) (X j ω) ∂μ) =
      if i = j then ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [ite_true, real_inner_self_eq_norm_sq] using
        ((hid i).norm.pow (n := 2)).integral_eq
    · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim)]
      have hh := (hind.indepFun hij).integral_bilin (hi i) (hi j) (innerSL ℝ)
      change (∫ ω, inner ℝ (X i ω) (X j ω) ∂μ) =
        inner ℝ (∫ ω, X i ω ∂μ) (∫ ω, X j ω ∂μ) at hh
      simpa only [(hid i).integral_eq, hmean, inner_zero_left] using hh
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hcross i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hcross _ j), hc]
  simp +contextual

/-- Uniform second-moment bound for square-root normalized centered iid sums. -/
theorem integral_normalized_sq_le (hLp : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (n : ℕ) :
    (∫ ω, ‖normalized X n ω‖ ^ 2 ∂μ) ≤ ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ := by
  by_cases hn : n = 0
  · subst n
    simpa [normalized] using (integral_nonneg (fun ω => sq_nonneg ‖X 0 ω‖))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnorm : ∀ ω, ‖normalized X n ω‖ ^ 2 =
      (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, X i ω‖ ^ 2 := by
    intro ω
    simp only [normalized, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_sum_sq hLp hind hid hmean]
  exact le_of_eq (by field_simp)

end Hilbert
end MathEconLib.Statistics.EmpiricalProcess
