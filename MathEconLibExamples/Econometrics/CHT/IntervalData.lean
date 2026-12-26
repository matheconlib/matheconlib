/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Centered
public import MathEconLib.Statistics.EmpiricalProcess.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Interval data and the worst violation over the identified set

In Example 1 of Chernozhukov, Hong and Tamer, each observation brackets an
unobserved outcome. The possible means lie between the expectations of the
two endpoints. The worst violation over that entire interval is determined by
the upward error of the lower sample mean and the downward error of the upper
sample mean. We prove the finite-sample reduction and derive the distributional
limit from iid square-integrable endpoint pairs. Endpoints may be dependent,
and the population interval may collapse. Calibration is a separate question.

## References

Victor Chernozhukov, Han Hong and Elie Tamer (2007), *Estimation and Confidence
Regions for Parameter Sets in Econometric Models*, Econometrica 75(5), 1243–1284.
https://doi.org/10.1111/j.1468-0262.2007.00794.x
Numbering follows the authors' 2006 MIT working paper 06-18B, §2.2, Example 1,
p. 7 and the discussion of (2.9) on p. 11. https://hdl.handle.net/1721.1/63545
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.CHT.IntervalData

open Filter MeasureTheory ProbabilityTheory Set
open MathEconLib.Statistics.EmpiricalProcess

/-- Coordinates 0 and 1 are the lower and upper endpoints, respectively. -/
abbrev Endpoints := EuclideanSpace ℝ (Fin 2)

/-- Sum of squared positive parts of the two sample moment inequalities. -/
def criterion (l u θ : ℝ) : ℝ :=
  max (l - θ) 0 ^ 2 + max (θ - u) 0 ^ 2

theorem criterion_eq_zero_iff (l u θ : ℝ) :
    criterion l u θ = 0 ↔ θ ∈ Icc l u := by
  unfold criterion
  constructor
  · intro h
    have h₁ : max (l - θ) 0 = 0 := by nlinarith [sq_nonneg (max (θ - u) 0)]
    have h₂ : max (θ - u) 0 = 0 := by nlinarith [sq_nonneg (max (l - θ) 0)]
    exact ⟨sub_nonpos.mp ((le_max_left _ _).trans h₁.le),
      sub_nonpos.mp ((le_max_left _ _).trans h₂.le)⟩
  · rintro ⟨h, h'⟩
    simp [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h')]

/-- The two sample inequalities cannot be violated together. Each possible
violation is largest at the corresponding endpoint of the population interval. -/
theorem worst_eq (a b l u : ℝ) (hab : a ≤ b) (hlu : l ≤ u) :
    sSup (criterion l u '' Icc a b) = max (max (l - a) 0 ^ 2) (max (b - u) 0 ^ 2) := by
  have upper : ∀ θ ∈ Icc a b, criterion l u θ ≤
      max (max (l - a) 0 ^ 2) (max (b - u) 0 ^ 2) := by
    rintro θ ⟨ha, hb⟩
    unfold criterion
    rcases le_total θ u with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), add_zero]
      exact le_max_of_le_left (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_left ha l) le_rfl) 2)
    · rw [max_eq_right (sub_nonpos.mpr (hlu.trans h)), zero_pow (by decide : 2 ≠ 0), zero_add]
      exact le_max_of_le_right (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_right hb u) le_rfl) 2)
  have hbd : BddAbove (criterion l u '' Icc a b) :=
    ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact upper θ hθ⟩
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
      (by rintro _ ⟨θ, hθ, rfl⟩; exact upper θ hθ)
  · exact max_le
      ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_csSup hbd (mem_image_of_mem _ (left_mem_Icc.mpr hab))))
      ((le_add_of_nonneg_left (sq_nonneg _)).trans
        (le_csSup hbd (mem_image_of_mem _ (right_mem_Icc.mpr hab))))

/-- Positive lower-endpoint error and negative upper-endpoint error. -/
def limitScore (z : Endpoints) : ℝ := max (max (z 0) 0 ^ 2) (max (-z 1) 0 ^ 2)

private lemma scale_sq (n : ℕ) (d : ℝ) :
    max (Real.sqrt n * d) 0 ^ 2 = (n : ℝ) * max d 0 ^ 2 := by
  rcases le_total 0 d with h | h
  · rw [max_eq_left h, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) h), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)]

variable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Endpoints) (μ : Measure Ω)

/-- Sample mean of endpoint j, with the zero convention for an empty sample. -/
def avg (n : ℕ) (ω : Ω) (j : Fin 2) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω j

/-- The identified interval is fixed when taking the supremum. -/
def statistic (n : ℕ) (ω : Ω) : ℝ :=
  let m := ∫ z, X 0 z ∂μ
  (n : ℝ) * sSup (criterion (avg X n ω 0) (avg X n ω 1) '' Icc (m 0) (m 1))

private lemma coord (n : ℕ) (ω : Ω) (j : Fin 2) :
    empirical X μ n ω j = Real.sqrt n * (avg X n ω j - (∫ z, X 0 z ∂μ) j) := by
  by_cases hn : n = 0
  · subst n; simp [empirical, normalized]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  let L : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (empirical X μ n ω) =
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, L (X i ω) - L (∫ z, X 0 z ∂μ))
  simp only [empirical, normalized, MathEconLib.Statistics.EmpiricalProcess.center,
    map_smul, smul_eq_mul, map_sum, map_sub, map_nsmul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Exact equality of the supremum statistic and a continuous function of
the joint empirical process. -/
theorem statistic_eq (n : ℕ) (ω : Ω)
    (hm : (∫ z, X 0 z ∂μ) 0 ≤ (∫ z, X 0 z ∂μ) 1) (ho : ∀ i, X i ω 0 ≤ X i ω 1) :
    statistic X μ n ω = limitScore (empirical X μ n ω) := by
  have hs : avg X n ω 0 ≤ avg X n ω 1 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ho i)) (by positivity)
  dsimp only [statistic, limitScore]
  rw [worst_eq _ _ _ _ hm hs, coord, coord, ← mul_neg, neg_sub, scale_sq, scale_sq,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]

/-- The law of the worst violation converges, with both endpoints driven by the
same Gaussian vector. The projection laws retain their full covariance structure. -/
theorem statistic_clt [IsProbabilityMeasure μ] (hLp : MemLp (X 0) 2 μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ho : ∀ i, ∀ᵐ ω ∂μ, X i ω 0 ≤ X i ω 1) :
    ∃ Q : ProbabilityMeasure Endpoints, IsGaussian (Q : Measure Endpoints) ∧
      (∀ L : Endpoints →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L) ∧
      TendstoInDistribution (statistic X μ) atTop limitScore (fun _ => μ)
        (Q : Measure Endpoints) := by
  obtain ⟨Q, hQ, hp⟩ := empirical_clt X μ hLp hi hd
  have hX := hLp.integrable (by norm_num)
  have hm : (∫ z, X 0 z ∂μ) 0 ≤ (∫ z, X 0 z ∂μ) 1 := by
    let L : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 0
    let U : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 1
    change L (∫ z, X 0 z ∂μ) ≤ U (∫ z, X 0 z ∂μ)
    rw [← L.integral_comp_comm hX, ← U.integral_comp_comm hX]
    exact integral_mono_ae (L.integrable_comp hX) (U.integrable_comp hX) (ho 0)
  refine ⟨Q, isGaussian_of_projectedGaussian hp, hp, ?_⟩
  have hc : Continuous limitScore := by
    unfold limitScore
    fun_prop
  apply (hQ.continuous_comp hc).congr _ (Filter.EventuallyEq.rfl)
  intro n
  filter_upwards [ae_all_iff.mpr ho] with ω hω
  exact (statistic_eq X μ n ω hm hω).symm

end MathEconLib.Examples.Econometrics.CHT.IntervalData
