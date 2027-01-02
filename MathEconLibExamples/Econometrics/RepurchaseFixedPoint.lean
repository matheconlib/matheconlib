/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.ContractivePath
public import MathEconLibExamples.Econometrics.RepurchaseBellman
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# A fixed value for a finite repurchase Bellman operator

A uniform strict bound on discounted absolute transition row sums gives a
contraction, including for signed interpolation weights. The grid, transition
matrix, flow, and purchase inclusive values are fixed in this theorem.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.RepurchaseFixedPoint

open MathEconLib.Examples.Econometrics.RepurchaseBellman
open MathEconLib.Examples.Econometrics.BellmanAdjoint
open Filter Topology
open scoped NNReal

/-- The scalar logit aggregator is nonexpansive in the keep index. -/
theorem lipschitz_logAddExp (x : ℝ) :
    LipschitzWith 1 (fun k : ℝ => Real.log (Real.exp x + Real.exp k)) := by
  have hd (k : ℝ) : HasDerivAt (fun k : ℝ => Real.log (Real.exp x + Real.exp k))
      (Real.exp k / (Real.exp x + Real.exp k)) k := by
    simpa using hasDerivAt_logAddExp (hasDerivAt_const k x) (hasDerivAt_id k)
  apply lipschitzWith_of_nnNorm_deriv_le (fun k => (hd k).differentiableAt)
  intro k
  rw [(hd k).deriv]
  change |Real.exp k / (Real.exp x + Real.exp k)| ≤ (1 : ℝ)
  rw [abs_of_pos (div_pos (Real.exp_pos k) (add_pos (Real.exp_pos x) (Real.exp_pos k)))]
  exact (div_le_one (add_pos (Real.exp_pos x) (Real.exp_pos k))).mpr
    (le_add_of_nonneg_left (Real.exp_pos x).le)

variable {S : Type*} [Fintype S]

/-- A uniform absolute row bound controls the Bellman operator in the sup norm. -/
theorem lipschitz_step (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (q : ℝ≥0)
    (hq : ∀ i, ∑ j, |β * P i j| ≤ q) : LipschitzWith q (step β f x P) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro v w
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg q.coe_nonneg (norm_nonneg _))).mpr
  intro i
  have hscalar := (lipschitz_logAddExp (x i)).norm_sub_le (keep β f P v i) (keep β f P w i)
  simp only [NNReal.coe_one, one_mul] at hscalar
  change ‖step β f x P v i - step β f x P w i‖ ≤ _
  apply hscalar.trans
  have heq : keep β f P v i - keep β f P w i = ∑ j, (β * P i j) * (v j - w j) := by
    simp [keep, expect, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [heq]
  calc
    ‖∑ j, (β * P i j) * (v j - w j)‖ ≤ ∑ j, ‖(β * P i j) * (v j - w j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |β * P i j| * ‖v - w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) j) (abs_nonneg _)
    _ = (∑ j, |β * P i j|) * ‖v - w‖ := by rw [Finset.sum_mul]
    _ ≤ q * ‖v - w‖ := mul_le_mul_of_nonneg_right (hq i) (norm_nonneg _)

/-- Banach existence and uniqueness, allowing signed transition entries. -/
theorem existsUnique_fixedPoint (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (q : ℝ≥0)
    (hq : q < 1) (hrows : ∀ i, ∑ j, |β * P i j| ≤ q) :
    ∃! v : S → ℝ, v = step β f x P v := by
  have hc : ContractingWith q (step β f x P) := ⟨hq, lipschitz_step β f x P q hrows⟩
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt.symm,
    fun v hv => hc.fixedPoint_unique hv.symm⟩

/-- The discounted absolute row test also bounds the local value Jacobian. -/
theorem rowBound_of_discounted {β : ℝ} {P : S → S → ℝ} {q : ℝ≥0}
    (hq : q < 1) (hrows : ∀ i, ∑ j, |β * P i j| ≤ q)
    (f : ℝ) (x v : S → ℝ) : RowBound (jacobian β f x P v) := by
  intro i
  obtain ⟨hr, hr'⟩ := retention_mem β f x P v i
  simp only [jacobian, mul_assoc, abs_mul, abs_of_pos hr, ← Finset.mul_sum]
  have hb := hrows i
  simp only [abs_mul, ← Finset.mul_sum] at hb
  exact lt_of_le_of_lt
    ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg β)
      (Finset.sum_nonneg fun j _ => abs_nonneg (P i j))) hr'.le).trans hb) (by exact_mod_cast hq)

/-- A locally uniform contraction makes the fixed value differentiable.
The tangent exists by the row bound. Testing the Bellman operator on its affine
approximation then identifies this tangent with the path derivative. -/
theorem differentiableAt_value
    {β f : ℝ → ℝ} {x v : ℝ → S → ℝ} {P : ℝ → S → S → ℝ} {t dβ df : ℝ}
    {dx : S → ℝ} {dP : S → S → ℝ} {q : ℝ≥0}
    (hβ : HasDerivAt β dβ t) (hf : HasDerivAt f df t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (dP i j) t)
    (hq : q < 1) (hrows : ∀ᶠ s in 𝓝 t, ∀ i, ∑ j, |β s * P s i j| ≤ q)
    (hfix : ∀ᶠ s in 𝓝 t, v s = step (β s) (f s) (x s) (P s) (v s)) :
    ∀ i, DifferentiableAt ℝ (fun s => v s i) t := by
  have hb := rowBound_of_discounted hq hrows.self_of_nhds (f t) (x t) (v t)
  obtain ⟨dv, hdv, _⟩ := existsUnique_tangent hb
    (source (β t) (f t) (x t) (P t) (v t) dβ df dx dP)
  let a := fun (s : ℝ) (i : S) => v t i + (s - t) * dv i
  have ha (i : S) : HasDerivAt (fun s => a s i) (dv i) t := by
    simpa [a] using (((hasDerivAt_id' t).sub_const t).mul_const (dv i)).const_add (v t i)
  have hat : a t = v t := by funext i; simp [a]
  have hLip := hrows.mono fun s hs => lipschitz_step (β s) (f s) (x s) (P s) q hs
  have htest (i : S) :
      HasDerivAt (fun s => step (β s) (f s) (x s) (P s) (a s) i) (dv i) t := by
    have hs := hasDerivAt_step hβ hf hx hP ha i
    rw [hat, ← hdv i] at hs
    exact hs
  intro i
  exact (ContractivePath.hasDerivAt_fixedPoint (dv := dv) hq hLip hfix htest i).differentiableAt

end MathEconLib.Examples.Econometrics.RepurchaseFixedPoint
