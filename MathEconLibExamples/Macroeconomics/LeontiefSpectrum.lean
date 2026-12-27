/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefProductivity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# The spectral test for Leontief productivity

Work over the complex spectrum, including for reducible real technologies.
A large eigenvalue contradicts the real comparison principle. Conversely,
scale the input coefficients continuously from zero to full strength.
Below unit spectral radius the inverse exists throughout this path, and
the output meeting unit demand cannot leave the positive orthant.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix
open scoped Matrix.Norms.Operator ENNReal NNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- Spectral radius of the complexification of a real technology matrix. -/
noncomputable def radius (A : Matrix I I ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map Complex.ofReal)

private theorem small (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map Complex.ofReal)) : ‖z‖ < 1 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero] at he
  by_contra! h
  have hb : (fun i ↦ ‖v i‖) ≤ A *ᵥ (fun i ↦ ‖v i‖) := by
    intro i
    calc
      ‖v i‖ ≤ ‖z‖ * ‖v i‖ := le_mul_of_one_le_left (norm_nonneg _) h
      _ = ‖(A.map Complex.ofReal *ᵥ v) i‖ := by rw [← he, Pi.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ∑ j, ‖(A.map Complex.ofReal) i j * v j‖ := norm_sum_le _ _
      _ = (A *ᵥ (fun j ↦ ‖v j‖)) i := by
        apply Finset.sum_congr rfl
        intro j _
        simp [Real.norm_eq_abs, abs_of_nonneg (ha i j)]
  exact hv (funext fun i ↦ norm_le_zero_iff.mp (no_growth ha hp hb i))

omit [DecidableEq I] in
theorem radius_lt_one (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A) :
    radius A < 1 := by
  classical
  unfold radius
  by_cases hs : (spectrum ℂ (A.map Complex.ofReal)).Nonempty
  · have h := spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (r := 1) hs
      (fun _ hz ↦ show ‖_‖₊ < (1 : ℝ≥0) from NNReal.coe_lt_coe.mp (small ha hp hz))
    simpa using h
  · rw [spectralRadius_eq_of_unital, Set.not_nonempty_iff_eq_empty.mp hs]
    simp

private theorem path_unit (hr : radius A < 1) (t : Set.Icc (0 : ℝ) 1) :
    IsUnit (1 - t.val • A) := by
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht, zero_smul, sub_zero]
    exact isUnit_one
  have hn : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm : (t.val : ℂ)⁻¹ ∉ spectrum ℂ (A.map Complex.ofReal) := by
    intro h
    unfold radius at hr
    rw [spectralRadius_eq_of_unital] at hr
    have hl : (‖(t.val : ℂ)⁻¹‖₊ : ℝ≥0∞) < 1 :=
      lt_of_le_of_lt (le_iSup₂_of_le _ h le_rfl) hr
    have hlt : ‖(t.val : ℂ)⁻¹‖ < 1 :=
      by
        have hh : ‖(t.val : ℂ)⁻¹‖₊ < 1 := ENNReal.coe_lt_coe.mp (by simpa using hl)
        exact NNReal.coe_lt_coe.mpr hh
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hlt
    exact (not_lt_of_ge (one_le_inv₀ ht |>.mpr t.property.2)) hlt
  have hu := spectrum.notMem_iff.mp hm
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have hmul := ((isUnit_iff_ne_zero.mpr hn).map
    (algebraMap ℂ (Matrix I I ℂ))).mul hu
  rw [← Algebra.smul_def, smul_sub, smul_inv_smul₀ hn] at hmul
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hmul ⊢
  intro h
  have hd := congrArg Complex.ofRealHom h
  rw [RingHom.map_det, _root_.map_sub, map_one, map_zero] at hd
  apply hmul
  convert hd using 3
  ext i j
  simp

omit [DecidableEq I] in
/-- Along the scaling path, unit demand keeps output at least one whenever
it is nonnegative. This makes the set of viable scales both open and closed. -/
theorem productive_of_radius (ha : ∀ i j, 0 ≤ A i j) (hr : radius A < 1) :
    Productive A := by
  classical
  let M := fun t : Set.Icc (0 : ℝ) 1 ↦ 1 - t.val • A
  let x := fun t ↦ (M t)⁻¹ *ᵥ (1 : I → ℝ)
  have hm : Continuous M := continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have hc : Continuous fun t ↦ (M t)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd : (M t).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (path_unit hr t))
    have hi : ContinuousAt Ring.inverse (M t).det := by
      simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hd
    exact (continuousAt_matrix_inv _ hi).comp hm.continuousAt
  have hx : Continuous x := hc.matrix_mulVec continuous_const
  have he (t : Set.Icc (0 : ℝ) 1) : x t - t.val • (A *ᵥ x t) = 1 := by
    have h : M t *ᵥ x t = 1 := by
      unfold x
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (path_unit hr t)),
        one_mulVec]
    unfold M at h
    rwa [sub_mulVec, one_mulVec, smul_mulVec] at h
  let U := {t | 0 ≤ x t}
  have hpos (t) (ht : t ∈ U) (i : I) : 0 < x t i := by
    have h : 0 ≤ A *ᵥ x t := by simpa using inputs_mono ha (show 0 ≤ x t from ht)
    have hi := congrFun (he t) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hi
    linarith [mul_nonneg t.property.1 (show 0 ≤ (A *ᵥ x t) i from h i)]
  have hcl : IsClosed U := isClosed_le continuous_const hx
  have hop : IsOpen U := by
    have eu : U = ⋂ i, {t | 0 < x t i} := by
      ext t
      rw [Set.mem_iInter]
      exact ⟨hpos t, fun h i ↦ (show 0 < x t i from h i).le⟩
    rw [eu]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp hx)
  have hne : U.Nonempty := by
    let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have hz : x z = 1 := by simpa [z] using he z
    exact ⟨z, show 0 ≤ x z by rw [hz]; exact fun _ ↦ zero_le_one⟩
  let u : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hu : u ∈ U := by rw [IsClopen.eq_univ ⟨hcl, hop⟩ hne]; exact Set.mem_univ _
  refine ⟨x u, hpos u hu, fun i ↦ ?_⟩
  have h : x u - A *ᵥ x u = 1 := by simpa [u] using he u
  exact sub_pos.mp (show 0 < (x u - A *ᵥ x u) i by rw [h]; exact zero_lt_one)

omit [DecidableEq I] in
/-- The strict unit threshold characterizes productivity. -/
theorem spectral_iff (ha : ∀ i j, 0 ≤ A i j) : Productive A ↔ radius A < 1 :=
  ⟨radius_lt_one ha, productive_of_radius ha⟩

end MathEconLibExamples.Leontief
