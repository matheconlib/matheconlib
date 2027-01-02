/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Optimization.SimplexQuadratic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathEconLib.Probability.FinDist.SquaredDistance
import Mathlib.Basic.Real.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining forecasts under squared error

A forecaster chooses nonnegative weights summing to one before observing the state. Each forecast
has an error in each state. Under a finite law, the mean squared error of the combination is the
quadratic form of the raw second moments of these errors. This allows bias, correlation and
duplicate forecasts. Centering the errors would discard the bias.

At an optimum the expected product of each error with the combined error is at least the mean
squared error of the combination, with equality for every forecast receiving positive weight.
The gap measures twice the largest shortfall from this inequality. It bounds both the excess
mean squared error and the mean squared difference from an optimal forecast under the same law.
All optimal combinations agree in states with positive probability. Their weights can differ,
and their forecasts may differ in states of probability zero.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Optimization

namespace MathEconLib.Examples.Econometrics.ForecastCombination

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : FinDist Ω) (e : ι → Ω → ℝ)

/-- Mean squared error when the individual forecast errors are `e i`. -/
noncomputable def mse (w : FinDist ι) : ℝ :=
  p.expect fun s ↦ (w.expect fun i ↦ e i s) ^ 2

/-- Averaging forecast errors gives the error of the combined forecast. -/
theorem mse_sub (f : ι → Ω → ℝ) (y : Ω → ℝ) (w : FinDist ι) :
    mse p (fun i s ↦ f i s - y s) w =
      p.expect fun s ↦ ((w.expect fun i ↦ f i s) - y s) ^ 2 := by
  simp only [mse, FinDist.expect_sub, FinDist.expect_const]

/-- The matrix of second moments of the errors, including their biases. -/
noncomputable def secondMoment : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ p.expect fun s ↦ e i s * e j s

private theorem dotProduct_expect_mul (x : ι → ℝ) (g : Ω → ℝ) :
    (x ⬝ᵥ fun i ↦ p.expect fun s ↦ e i s * g s) =
      p.expect fun s ↦ (x ⬝ᵥ fun i ↦ e i s) * g s := by
  simp only [dotProduct, FinDist.expect_eq_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Each coordinate measures the expected product of one error with the combined error. -/
theorem secondMoment_mulVec (x : ι → ℝ) (i : ι) :
    (secondMoment p e).mulVec x i = p.expect fun s ↦ (x ⬝ᵥ fun j ↦ e j s) * e i s := by
  rw [← dotProduct_expect_mul, Matrix.mulVec, dotProduct_comm]
  simp only [secondMoment, Matrix.of_apply, mul_comm]

private theorem dotProduct_secondMoment (x : ι → ℝ) :
    x ⬝ᵥ (secondMoment p e).mulVec x = p.expect fun s ↦ (x ⬝ᵥ fun i ↦ e i s) ^ 2 := by
  rw [funext (secondMoment_mulVec p e x)]
  simp_rw [sq, mul_comm (x ⬝ᵥ _) (e _ _)]
  exact dotProduct_expect_mul p e x _

/-- The mean squared error is the quadratic form of the second moments. -/
theorem mse_eq_dotProduct (w : FinDist ι) :
    mse p e w = w.pmf ⬝ᵥ (secondMoment p e).mulVec w.pmf :=
  (dotProduct_secondMoment p e w.pmf).symm

omit [Fintype ι] in
/-- Every finite error law gives a positive semidefinite second moment matrix. -/
theorem secondMoment_posSemidef [Finite ι] : (secondMoment p e).PosSemidef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [secondMoment, mul_comm]
  · rw [star_trivial, dotProduct_secondMoment]
    exact p.expect_nonneg _ fun _ ↦ sq_nonneg _

private noncomputable def risk : QuadraticMap ℝ (ι → ℝ) ℝ := by
  classical exact (Matrix.toBilin' (secondMoment p e)).toQuadraticMap

private theorem risk_apply (x : ι → ℝ) :
    risk p e x = x ⬝ᵥ (secondMoment p e).mulVec x := by
  simp [risk, Matrix.toBilin'_apply']

private theorem risk_nonneg (x : ι → ℝ) : 0 ≤ risk p e x := by
  rw [risk_apply]
  simpa using (secondMoment_posSemidef p e).dotProduct_mulVec_nonneg x

private theorem risk_pmf (w : FinDist ι) : risk p e w.pmf = mse p e w :=
  (risk_apply p e w.pmf).trans (mse_eq_dotProduct p e w).symm

/-- An optimal combination exists whenever there is at least one forecast. -/
theorem exists_forall_mse_le [Nonempty ι] : ∃ w, ∀ v, mse p e w ≤ mse p e v := by
  simpa only [risk_pmf, LinearMap.zero_apply, add_zero] using
    SimplexQuadratic.exists_forall_le (risk p e) 0

variable (w : FinDist ι)

private theorem partialDeriv_risk [DecidableEq ι] (i : ι) :
    SimplexQuadratic.partialDeriv (risk p e) 0 w i =
      2 * (secondMoment p e).mulVec w.pmf i := by
  have hs := (secondMoment_posSemidef p e).isHermitian.isSymm
  rw [SimplexQuadratic.partialDeriv, QuadraticMap.slope_apply, QuadraticMap.polar,
    risk_apply, risk_apply, risk_apply, LinearMap.zero_apply, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add,
    hs.dotProduct_mulVec_comm (x := w.pmf) (y := Pi.single i 1)]
  simp only [single_dotProduct, one_mul]
  ring

private theorem expect_partialDeriv_risk [DecidableEq ι] :
    w.expect (SimplexQuadratic.partialDeriv (risk p e) 0 w) = 2 * mse p e w := by
  rw [funext (partialDeriv_risk p e w), mse_eq_dotProduct]
  exact w.expect_smul 2 ((secondMoment p e).mulVec w.pmf)

/-- Optimal weights equate the expected product of each active forecast error and the combined
error to the combined mean squared error. Inactive forecasts have weakly larger products. -/
theorem forall_mse_le_iff_support :
    (∀ v, mse p e w ≤ mse p e v) ↔ ∀ i, mse p e w ≤ (secondMoment p e).mulVec w.pmf i ∧
      (0 < w.pmf i → (secondMoment p e).mulVec w.pmf i = mse p e w) := by
  classical
  have h := SimplexQuadratic.forall_le_iff_exists (Q := risk p e) (c := 0) (w := w)
    fun _ ↦ risk_nonneg p e _
  simp only [risk_pmf, LinearMap.zero_apply, add_zero] at h
  rw [h]
  constructor
  · rintro ⟨t, ht⟩
    have he : 2 * mse p e w = t := by
      rw [← expect_partialDeriv_risk, ← w.expect_const t]
      exact le_antisymm
        (w.expect_mono_of_support _ _ fun i hi ↦ ((ht i).2 (Finset.mem_filter.1 hi).2).le)
        (w.expect_mono _ _ fun i ↦ (ht i).1)
    intro i
    have hi := ht i
    rw [partialDeriv_risk, ← he] at hi
    exact ⟨by linarith [hi.1], fun hp ↦ by linarith [hi.2 hp]⟩
  · intro hw
    refine ⟨2 * mse p e w, fun i ↦ ?_⟩
    rw [partialDeriv_risk]
    exact ⟨by linarith [(hw i).1], fun hi ↦ by rw [(hw i).2 hi]⟩

/-- The Frank–Wolfe gap in units of mean squared error. It depends only on the candidate and
the error second moments. -/
noncomputable def gap : ℝ :=
  2 * (mse p e w - ⨅ i, (secondMoment p e).mulVec w.pmf i)

private theorem gap_eq [DecidableEq ι] :
    SimplexQuadratic.gap (risk p e) 0 w = gap p e w := by
  rw [SimplexQuadratic.gap, expect_partialDeriv_risk, funext (partialDeriv_risk p e w), gap,
    mul_sub, Real.mul_iInf_of_nonneg zero_le_two]

/-- The gain from switching to any other combination cannot exceed the candidate's gap. -/
theorem mse_le_add_gap (v : FinDist ι) : mse p e w ≤ mse p e v + gap p e w := by
  classical
  simpa only [risk_pmf, LinearMap.zero_apply, add_zero, gap_eq] using
    SimplexQuadratic.add_le_add_gap (Q := risk p e) (c := 0) (w := w)
      (fun _ ↦ risk_nonneg p e _) v

/-- A combination is optimal exactly when its gap vanishes. -/
theorem forall_mse_le_iff_gap_eq_zero : (∀ v, mse p e w ≤ mse p e v) ↔ gap p e w = 0 := by
  classical
  simpa only [risk_pmf, LinearMap.zero_apply, add_zero, gap_eq] using
    SimplexQuadratic.forall_le_iff_gap_eq_zero (Q := risk p e) (c := 0) (w := w)
      (fun _ ↦ risk_nonneg p e _)

/-- Under the given law, the mean squared difference between the candidate's combined error and
that of any optimum is at most the gap, even when several weight vectors are optimal. -/
theorem expect_sq_sub_le_gap {v : FinDist ι} (hv : ∀ u, mse p e v ≤ mse p e u) :
    (p.expect fun s ↦ ((v.expect fun i ↦ e i s) - w.expect fun i ↦ e i s) ^ 2) ≤
      gap p e w := by
  classical
  have h := SimplexQuadratic.map_sub_le_gap (Q := risk p e) (c := 0) (w := w) (v := v)
    (by simpa only [risk_pmf, LinearMap.zero_apply, add_zero] using hv)
  rw [gap_eq, risk_apply, dotProduct_secondMoment] at h
  simp_rw [sub_dotProduct] at h
  exact h

/-- Given an optimal combination, another is optimal exactly when their combined errors agree
on the support of the state distribution. -/
theorem forall_mse_le_iff_eq_on_support (hw : ∀ u, mse p e w ≤ mse p e u) (v : FinDist ι) :
    (∀ u, mse p e v ≤ mse p e u) ↔ ∀ s ∈ p.support,
      (v.expect fun i ↦ e i s) = w.expect fun i ↦ e i s := by
  constructor
  · intro hv
    have h := expect_sq_sub_le_gap p e w hv
    rw [(forall_mse_le_iff_gap_eq_zero p e w).1 hw] at h
    apply (p.expect_norm_sub_sq_eq_zero_iff
      (fun s ↦ v.expect fun i ↦ e i s) (fun s ↦ w.expect fun i ↦ e i s)).1
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_antisymm h (p.expect_nonneg _ fun _ ↦ sq_nonneg _)
  · intro he u
    refine le_trans ?_ (hw u)
    unfold mse
    exact p.expect_mono_of_support _ _ fun s hs ↦ by rw [he s hs]

/-- For forecasts of a common target, optimality relative to an optimum is equivalent
to matching its prediction in every state of positive probability. -/
theorem forall_mse_sub_le_iff_eq_on_support (f : ι → Ω → ℝ) (y : Ω → ℝ)
    (hw : ∀ u, mse p (fun i s ↦ f i s - y s) w ≤ mse p (fun i s ↦ f i s - y s) u)
    (v : FinDist ι) :
    (∀ u, mse p (fun i s ↦ f i s - y s) v ≤ mse p (fun i s ↦ f i s - y s) u) ↔
      ∀ s ∈ p.support, (v.expect fun i ↦ f i s) = w.expect fun i ↦ f i s := by
  rw [forall_mse_le_iff_eq_on_support p _ w hw v]
  simp only [FinDist.expect_sub, FinDist.expect_const, sub_left_inj]

end MathEconLib.Examples.Econometrics.ForecastCombination
