/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Resource exposure at a simple critical root

Approach a positive simple root ρ from above in the denominator of A/t.
At the Perron root this is the productive side. A zero coefficient is
possible when demand or resource use misses the critical mode.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix Filter Topology Polynomial

variable {I R : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  {ρ : ℝ} {q : ℝ[X]}

/-- The simple-root factorization gives the exact coefficient of
1/(t − ρ) without choosing or normalizing eigenvectors. -/
theorem critical_resources (hr : 0 < ρ) (hf : A.charpoly = (X - C ρ) * q)
    (hq : q.eval ρ ≠ 0) (B : Matrix R I ℝ) (d : I → ℝ) :
    Tendsto (fun t : ℝ ↦ (t - ρ) • (B *ᵥ ((1 - t⁻¹ • A)⁻¹ *ᵥ d))) (𝓝[>] ρ)
      (𝓝 ((ρ / q.eval ρ) • (B *ᵥ ((ρ • (1 : Matrix I I ℝ) - A).adjugate *ᵥ d)))) := by
  let M := fun t : ℝ ↦ t • (1 : Matrix I I ℝ) - A
  have hm : Continuous M := (continuous_id.smul continuous_const).sub continuous_const
  have hb : Continuous (fun t ↦ B *ᵥ ((M t).adjugate *ᵥ d)) :=
    continuous_const.matrix_mulVec (hm.matrix_adjugate.matrix_mulVec continuous_const)
  have ht : Tendsto (fun t : ℝ ↦ t / q.eval t) (𝓝[>] ρ) (𝓝 (ρ / q.eval ρ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.div q.continuous.continuousAt hq)
  apply (ht.smul (tendsto_nhdsWithin_of_tendsto_nhds (hb.tendsto ρ))).congr'
  have hn : ∀ᶠ t in 𝓝[>] ρ, q.eval t ≠ 0 :=
    tendsto_nhdsWithin_of_tendsto_nhds (q.continuous.tendsto ρ) |>.eventually_ne hq
  filter_upwards [hn, self_mem_nhdsWithin] with t hqt htr
  have hlt : ρ < t := htr
  have hdet : (M t).det = (t - ρ) * q.eval t := by
    simpa [M, Matrix.scalar_apply, smul_one_eq_diagonal, hf] using (A.eval_charpoly t).symm
  have hne := sub_ne_zero.mpr hlt.ne'
  have hi : (1 - t⁻¹ • A)⁻¹ = t • (M t)⁻¹ := by
    apply inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_sub, smul_inv_smul₀ (hr.trans hlt).ne']
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet.symm ▸ mul_ne_zero hne hqt))
  rw [hi, Matrix.inv_def, Ring.inverse_eq_inv, hdet, smul_mulVec, smul_mulVec,
    mulVec_smul, mulVec_smul, smul_smul, smul_smul]
  congr 1
  rw [_root_.mul_inv_rev, div_eq_mul_inv]
  calc
    _ = (t - ρ) * (t - ρ)⁻¹ * (t * (q.eval t)⁻¹) := by rw [mul_inv_cancel₀ hne, one_mul]
    _ = _ := by ac_rfl

/-- Positive exposure forces the specified resource bill to diverge. -/
theorem critical_diverges (hr : 0 < ρ) (hf : A.charpoly = (X - C ρ) * q)
    (hq : q.eval ρ ≠ 0) (B : Matrix R I ℝ) (d : I → ℝ) (r : R)
    (hex : 0 < ((ρ / q.eval ρ) • (B *ᵥ ((ρ • (1 : Matrix I I ℝ) - A).adjugate *ᵥ d))) r) :
    Tendsto (fun t : ℝ ↦ (B *ᵥ ((1 - t⁻¹ • A)⁻¹ *ᵥ d)) r) (𝓝[>] ρ) atTop := by
  have h := tendsto_pi_nhds.mp (critical_resources hr hf hq B d) r
  have hg : Tendsto (fun t ↦ t - ρ) (𝓝[>] ρ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi ρ) (tendsto_id.sub (tendsto_const_nhds (x := ρ))) :
        Tendsto (fun t ↦ t - ρ) (𝓝[>] ρ) (𝓝 (ρ - ρ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  apply (h.pos_mul_atTop hex (tendsto_inv_nhdsGT_zero.comp hg)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (t - ρ), mul_inv_cancel_right₀ (sub_ne_zero.mpr (show ρ < t from ht).ne')]

end MathEconLibExamples.Leontief
