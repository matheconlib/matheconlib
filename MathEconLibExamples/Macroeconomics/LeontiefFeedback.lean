/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
public import MathEconLibExamples.Macroeconomics.LeontiefSpectrum
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith

/-!
# Single input shocks and the Leontief feedback threshold

Column i propagates demand for input i. Its entry in row j closes the loop
when activity j requires more of i. This is a finite change at fixed demand.
The calculation is the single-entry case of the Sherman–Morrison identity.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {i j : I} {h : ℝ}

private theorem residual (hu : IsUnit (1 - A)) (i j : I) (h : ℝ) (x d : I → ℝ) :
    (1 - (A + single i j h)) *ᵥ x = d ↔
      x = (1 - A)⁻¹ *ᵥ d + (h * x j) • ((1 - A)⁻¹).col i := by
  rw [← sub_sub, sub_mulVec, sub_eq_iff_eq_add, single_mulVec]
  change (1 - A) *ᵥ x = d + Pi.single i (h * x j) ↔ _
  rw [← (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hu)).eq_iff,
    mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec,
    mulVec_add, mulVec_single]
  have es : MulOpposite.op (h * x j) • ((1 - A)⁻¹).col i =
      (h * x j) • ((1 - A)⁻¹).col i := by
    ext k
    exact mul_comm _ _
  rw [es]

/-- An increase is sustainable exactly below unit feedback, including zero shocks. -/
theorem shock_iff (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A) (hh : 0 ≤ h) (i j : I) :
    Productive (A + single i j h) ↔ h * (1 - A)⁻¹ j i < 1 := by
  obtain ⟨hu, hn⟩ := (inverse_iff ha).mp hp
  have ht : ∀ k l, 0 ≤ (A + single i j h) k l := by
    intro k l
    rw [Matrix.add_apply, single_apply]
    exact add_nonneg (ha k l) (by split <;> first | assumption | exact le_rfl)
  constructor
  · intro hs
    obtain ⟨x, hx, he⟩ := (demand_iff ht).mp hs (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    have hb : 1 ≤ x j := by
      have e := congrFun he j
      rw [Pi.add_apply] at e
      exact (le_add_of_nonneg_left (requirements_nonneg ht hx j)).trans e.ge
    have e := congrFun ((residual hu i j h x (fun _ ↦ 1)).mp (by
      rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add']; exact he)) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply] at e
    have hpos : 0 < ((1 - A)⁻¹ *ᵥ (fun _ ↦ 1)) j := by
      have hhx := (output_iff ha hp _ (fun _ ↦ 1)).mpr rfl
      have ee := congrFun hhx j
      rw [Pi.add_apply] at ee
      exact ee.symm ▸ add_pos_of_nonneg_of_pos
        (requirements_nonneg ha (requirements_nonneg hn (fun _ ↦ zero_le_one)) j) zero_lt_one
    by_contra! hw
    nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ x j from hx j)]
  · intro hs
    apply (demand_iff ht).mpr
    intro d hd
    let y := (1 - A)⁻¹ *ᵥ d
    let c := h * y j / (1 - h * (1 - A)⁻¹ j i)
    have hy : 0 ≤ y := requirements_nonneg hn hd
    have hc : 0 ≤ c := div_nonneg (mul_nonneg hh (hy j)) (sub_nonneg.mpr hs.le)
    refine ⟨y + c • ((1 - A)⁻¹).col i, add_nonneg hy
      (smul_nonneg hc (fun k ↦ hn k i)), ?_⟩
    rw [← sub_eq_iff_eq_add']
    suffices e : (1 - (A + single i j h)) *ᵥ (y + c • ((1 - A)⁻¹).col i) = d by
      rwa [sub_mulVec, one_mulVec] at e
    apply (residual hu i j h _ d).mpr
    have ec : h * ((y + c • ((1 - A)⁻¹).col i) j) = c := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply]
      have eq := (div_eq_iff (sub_pos.mpr hs).ne').mp (show h * y j / _ = c from rfl)
      linarith
    rw [ec]

/-- At equality the old input column is a nonzero null vector. -/
theorem shock_singular (hu : IsUnit (1 - A)) (he : h * (1 - A)⁻¹ j i = 1) :
    ¬ IsUnit (1 - (A + single i j h)) := by
  intro ht
  have ez : ((1 - A)⁻¹).col i = 0 := by
    apply mulVec_injective_iff_isUnit.mpr ht
    rw [mulVec_zero, residual hu, mulVec_zero, zero_add, col_apply, he, one_smul]
  have e := congrFun ez j
  simp only [col_apply, Pi.zero_apply] at e
  simp [e] at he

/-- Without a return path every finite nonnegative increase is sustainable. -/
theorem no_feedback (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (he : (1 - A)⁻¹ j i = 0) (hh : 0 ≤ h) : Productive (A + single i j h) := by
  rw [shock_iff ha hp hh, he, mul_zero]
  exact zero_lt_one

omit [Fintype I] in
/-- Physical feasibility of a single reduction and its weak improvement order. -/
theorem cut_feasible (ha : ∀ k l, 0 ≤ A k l) (hh : 0 ≤ h) (hc : h ≤ A i j) :
    (∀ k l, 0 ≤ (A - single i j h) k l) ∧ (∀ k l, (A - single i j h) k l ≤ A k l) := by
  constructor <;> intro k l <;> rw [Matrix.sub_apply, single_apply]
  · apply sub_nonneg.mpr
    split
    · next e => exact e.1 ▸ e.2 ▸ hc
    · exact ha k l
  · exact sub_le_self _ (by split <;> first | assumption | exact le_rfl)

/-- Finite output saving. The baseline j output is discounted by feedback.
No sign restriction on final demand is required for the identity. -/
theorem cut_output (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hh : 0 ≤ h) (hc : h ≤ A i j) (d : I → ℝ) :
    (1 - A)⁻¹ *ᵥ d - (1 - (A - single i j h))⁻¹ *ᵥ d =
      (h * ((1 - A)⁻¹ *ᵥ d) j / (1 + h * (1 - A)⁻¹ j i)) • ((1 - A)⁻¹).col i := by
  obtain ⟨hu, hn⟩ := (inverse_iff ha).mp hp
  obtain ⟨ht, hl⟩ := cut_feasible ha hh hc
  have hv := ((inverse_iff ht).mp (productive_of_reduction hp hl)).1
  let y := (1 - (A - single i j h))⁻¹ *ᵥ d
  have eq : (1 - A)⁻¹ *ᵥ d - y = (h * y j) • ((1 - A)⁻¹).col i := by
    unfold y
    rw [output_savings hu hv, sub_sub_cancel, single_mulVec]
    change (1 - A)⁻¹ *ᵥ Pi.single i (h * y j) = _
    rw [mulVec_single]
    ext k
    exact mul_comm _ _
  have e := congrFun eq j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply] at e
  have hd : 0 < 1 + h * (1 - A)⁻¹ j i := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hh (hn j i))
  have ec : h * ((1 - A)⁻¹ *ᵥ d) j / (1 + h * (1 - A)⁻¹ j i) = h * y j := by
    apply (div_eq_iff hd.ne').mpr
    linarith [congrArg (h * ·) e]
  rw [ec]
  exact eq

/-- The same threshold tests the complex spectral radius even for reducible networks. -/
theorem shock_spectral (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hh : 0 ≤ h) (i j : I) :
    radius (A + single i j h) < 1 ↔ h * (1 - A)⁻¹ j i < 1 := by
  rw [← shock_iff ha hp hh]
  refine (spectral_iff ?_).symm
  intro k l
  rw [Matrix.add_apply, single_apply]
  exact add_nonneg (ha k l) (by split <;> first | assumption | exact le_rfl)

/-- Positive feedback gives a finite open interval, with singular right endpoint. -/
theorem shock_radius (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hf : 0 < (1 - A)⁻¹ j i) :
    (∀ u : ℝ, 0 ≤ u → (Productive (A + single i j u) ↔ u < 1 / (1 - A)⁻¹ j i)) ∧
    ¬ IsUnit (1 - (A + single i j (1 / (1 - A)⁻¹ j i))) :=
  ⟨fun _ hu ↦ (shock_iff ha hp hu i j).trans (lt_div_iff₀ hf).symm,
    shock_singular ((inverse_iff ha).mp hp).1 (div_mul_cancel₀ _ hf.ne')⟩

end MathEconLibExamples.Leontief
