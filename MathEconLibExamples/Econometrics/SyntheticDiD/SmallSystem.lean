/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Threshold
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A feature-dimensional system for simplex ridge fitting

For a proposed donor support, center the donor rows at their support mean.
A linear system in the feature coordinates gives the ridge residual and hence
an exact threshold certificate. The supplied `FinDist` carries feasibility and
normalization; the support signs and linear equations remain explicit premises.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Affine score before truncating at zero. -/
noncomputable def supportScore (x : I → J → ℝ) (m : J → ℝ) (k : ℝ)
    (v : J → ℝ) (i : I) : ℝ :=
  k + ∑ j, (x i j - m j) * v j

/-- The ridge equations have one coordinate per feature, regardless of donor count. -/
def SmallSystem (x : I → J → ℝ) (y m : J → ℝ) (S : Finset I)
    (r : ℝ) (v : J → ℝ) : Prop :=
  ∀ j, r * v j + ∑ i ∈ S, (x i j - m j) *
    (∑ h, (x i h - m h) * v h) = y j - m j

omit [Fintype I] in
/-- Pairing a ridge system with its argument gives a sum of nonnegative squares. -/
theorem smallSystem_energy (z : I → J → ℝ) (S : Finset I) (r : ℝ) (v : J → ℝ) :
    (∑ j, v j * (r * v j + ∑ i ∈ S, z i j * (∑ h, z i h * v h))) =
      r * ∑ j, (v j)^2 + ∑ i ∈ S, (∑ j, z i j * v j)^2 := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have hh : (∑ j, v j * ∑ i ∈ S, z i j * (∑ h, z i h * v h)) =
        ∑ i ∈ S, ∑ j, v j * (z i j * (∑ h, z i h * v h)) := by
      calc
        _ = ∑ j, ∑ i ∈ S, v j * (z i j * (∑ h, z i h * v h)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.mul_sum _ _ _
        _ = _ := Finset.sum_comm
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j, v j * (z i j * ∑ h, z i h * v h)) =
          (∑ j, z i j * v j) * (∑ h, z i h * v h) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by ring

omit [Fintype I] in
/-- Positive ridge makes the small linear system injective, with no rank assumption. -/
theorem SmallSystem.unique (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) {r : ℝ} (hr : 0 < r) {v u : J → ℝ}
    (hv : SmallSystem x y m S r v) (hu : SmallSystem x y m S r u) : v = u := by
  have hz (j : J) :
      r * (v j - u j) + ∑ i ∈ S, (x i j - m j) *
        (∑ h, (x i h - m h) * (v h - u h)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 := hv j
    have h2 := hu j
    linarith
  have he := smallSystem_energy (fun i j ↦ x i j - m j) S r (fun j ↦ v j - u j)
  simp only [hz, mul_zero, Finset.sum_const_zero] at he
  have hn : 0 ≤ ∑ i ∈ S, (∑ j, (x i j - m j) * (v j - u j))^2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : (∑ j, (v j - u j)^2) = 0 := by
    have hn' : 0 ≤ ∑ j, (v j - u j)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  funext j
  have hj : (v j - u j)^2 ≤ ∑ h, (v h - u h)^2 :=
    Finset.single_le_sum (fun h _ ↦ sq_nonneg (v h - u h)) (Finset.mem_univ j)
  rw [hd] at hj
  nlinarith [sq_nonneg (v j - u j)]

omit [Fintype I] in
/-- Positive ridge gives a unique solution for every target, even for singular features. -/
theorem existsUnique_smallSystem (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) {r : ℝ} (hr : 0 < r) : ∃! v, SmallSystem x y m S r v := by
  let L : (J → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v j ↦ r * v j + ∑ i ∈ S, (x i j - m j) *
          (∑ h, (x i h - m h) * v h)
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c a
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hh (i : I) : (∑ h, (x i h - m h) * (c * a h)) =
            c * ∑ h, (x i h - m h) * a h := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          ring
        simp only [hh]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring }
  have hi : Function.Injective L := by
    intro a b hab
    apply SmallSystem.unique x (fun j ↦ L a j + m j) m S hr
    · intro j
      change L a j = L a j + m j - m j
      ring
    · intro j
      change L b j = L a j + m j - m j
      rw [hab]
      ring
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi (fun j ↦ y j - m j)
  have hsys : SmallSystem x y m S r v := by
    intro j
    exact congrFun hv j
  exact ⟨v, hsys, fun u hu ↦ SmallSystem.unique x y m S hr hu hsys⟩

omit [Fintype I] [Fintype J] in
/-- The arithmetic mean on a nonempty support satisfies the centering premise. -/
theorem sum_sub_support_mean (x : I → J → ℝ) (S : Finset I)
    (hS : S.Nonempty) (j : J) :
    ∑ i ∈ S, (x i j - (∑ a ∈ S, x a j) / S.card) = 0 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn, sub_self]

omit [Fintype I] in
/-- Centering and the reciprocal support size normalize the affine scores. -/
theorem sum_supportScore (x : I → J → ℝ) (m : J → ℝ)
    (S : Finset I) (hS : S.Nonempty) (v : J → ℝ)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0) :
    ∑ i ∈ S, supportScore x m (1 / S.card) v i = 1 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hz : (∑ i ∈ S, ∑ j, (x i j - m j) * v j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hmean, zero_mul, Finset.sum_const_zero]
  simp only [supportScore, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hz, add_zero]
  exact mul_one_div_cancel hn

/-- Nonnegative support scores construct a normalized feasible distribution.
Scores outside the proposed support are assigned zero. -/
theorem exists_finDist_supportScore (x : I → J → ℝ) (m : J → ℝ)
    (S : Finset I) (hS : S.Nonempty) (v : J → ℝ)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hpos : ∀ i ∈ S, 0 ≤ supportScore x m (1 / S.card) v i) :
    ∃ w : FinDist I,
      (∀ i ∈ S, w.pmf i = supportScore x m (1 / S.card) v i) ∧
      (∀ i, i ∉ S → w.pmf i = 0) := by
  classical
  let f : I → ℝ := fun i ↦ if i ∈ S then supportScore x m (1 / S.card) v i else 0
  have hf : ∑ i, f i = 1 := by
    calc
      _ = ∑ i ∈ S, f i := (Finset.sum_subset (Finset.subset_univ S) (by
        intro i _ hi
        simp [f, hi])).symm
      _ = ∑ i ∈ S, supportScore x m (1 / S.card) v i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [f, ite_eq_left hi]
      _ = 1 := sum_supportScore x m S hS v hmean
  let w : FinDist I := ⟨f, (by
    intro i
    by_cases hi : i ∈ S
    · simpa only [f, ite_eq_left hi] using hpos i hi
    · simp only [f, ite_eq_right hi, le_refl]), hf⟩
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    change f i = _
    simp only [f, ite_eq_left hi]
  · intro i hi
    change f i = _
    simp only [f, ite_eq_right hi]

/-- The support mean condition removes the constant score from the prediction. -/
theorem prediction_eq_support_covariance (x : I → J → ℝ) (m : J → ℝ)
    (S : Finset I) (k : ℝ) (v : J → ℝ) (w : FinDist I)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hon : ∀ i ∈ S, w.pmf i = supportScore x m k v i)
    (hoff : ∀ i, i ∉ S → w.pmf i = 0) (j : J) :
    w.expect (fun i ↦ x i j) = m j +
      ∑ i ∈ S, (x i j - m j) * (∑ h, (x i h - m h) * v h) := by
  classical
  have hs : w.expect (fun i ↦ x i j - m j) =
      ∑ i ∈ S, w.pmf i * (x i j - m j) := by
    rw [FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    exact (Finset.sum_subset (Finset.subset_univ S) (by
      intro i _ hi
      change w.pmf i * (x i j - m j) = 0
      rw [hoff i hi, zero_mul])).symm
  have he : ∑ i ∈ S, w.pmf i * (x i j - m j) =
      k * (∑ i ∈ S, (x i j - m j)) +
      ∑ i ∈ S, (x i j - m j) * (∑ h, (x i h - m h) * v h) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hon i hi, supportScore]
    ring
  rw [FinDist.expect_sub, FinDist.expect_const] at hs
  rw [he, hmean, mul_zero, zero_add] at hs
  linarith

/-- The small system identifies the fitted residual as minus ridge times its solution. -/
theorem residual_eq_of_smallSystem (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) (r k : ℝ) (v : J → ℝ) (w : FinDist I)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hon : ∀ i ∈ S, w.pmf i = supportScore x m k v i)
    (hoff : ∀ i, i ∉ S → w.pmf i = 0)
    (hsys : SmallSystem x y m S r v) (j : J) :
    w.expect (fun i ↦ x i j) - y j = -(r * v j) := by
  have hp := prediction_eq_support_covariance x m S k v w hmean hon hoff j
  have hh := hsys j
  linarith

/-- Centered features and target make zero intercept satisfy intercept stationarity. -/
theorem sum_residual_zero_of_centered (x : I → J → ℝ) (y : J → ℝ)
    (w : FinDist I) (hx : ∀ i, ∑ j, x i j = 0) (hy : ∑ j, y j = 0) :
    ∑ j, (0 + w.expect (fun i ↦ x i j) - y j) = 0 := by
  simp only [zero_add, Finset.sum_sub_distrib, FinDist.expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hx, mul_zero, Finset.sum_const_zero, hy, sub_self]

/-- The small system and support signs imply the exact positive-part ridge equation. -/
theorem threshold_eq_of_smallSystem (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) {r : ℝ} (hr : 0 < r) (k : ℝ) (v : J → ℝ) (w : FinDist I)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hon : ∀ i ∈ S, w.pmf i = supportScore x m k v i)
    (hoff : ∀ i, i ∉ S → w.pmf i = 0)
    (hsign : ∀ i, i ∉ S → supportScore x m k v i ≤ 0)
    (hsys : SmallSystem x y m S r v) (i : I) :
    r * w.pmf i = max 0 (r * (k - ∑ j, m j * v j) -
      ∑ j, (0 + w.expect (fun a ↦ x a j) - y j) * x i j) := by
  classical
  have he : r * (k - ∑ j, m j * v j) -
      ∑ j, (0 + w.expect (fun a ↦ x a j) - y j) * x i j =
      r * supportScore x m k v i := by
    simp only [zero_add, residual_eq_of_smallSystem x y m S r k v w hmean hon hoff hsys,
      supportScore, sub_mul, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, mul_sub, mul_add]
    have hsum : ∑ j, -(r * v j) * x i j = -(∑ j, r * (x i j * v j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  rw [he]
  by_cases hi : i ∈ S
  · rw [← hon i hi, max_eq_right (mul_nonneg hr.le (w.nonneg i))]
  · rw [hoff i hi, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr.le (hsign i hi))]

/-- A feasible support solution with centered features is a global ridge fit. -/
theorem isFit_of_smallSystem (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) {r : ℝ} (hr : 0 < r) (k : ℝ) (v : J → ℝ) (w : FinDist I)
    (hx : ∀ i, ∑ j, x i j = 0) (hy : ∑ j, y j = 0)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hon : ∀ i ∈ S, w.pmf i = supportScore x m k v i)
    (hoff : ∀ i, i ∉ S → w.pmf i = 0)
    (hsign : ∀ i, i ∉ S → supportScore x m k v i ≤ 0)
    (hsys : SmallSystem x y m S r v) : IsFit x y r w 0 := by
  apply isFit_of_threshold x y hr w 0 (r * (k - ∑ j, m j * v j))
  · exact sum_residual_zero_of_centered x y w hx hy
  · exact threshold_eq_of_smallSystem x y m S hr k v w hmean hon hoff hsign hsys

/-- A sign-valid small-system solution constructs globally optimal simplex weights. -/
theorem exists_fit_of_smallSystem (x : I → J → ℝ) (y m : J → ℝ)
    (S : Finset I) (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) (v : J → ℝ)
    (hx : ∀ i, ∑ j, x i j = 0) (hy : ∑ j, y j = 0)
    (hmean : ∀ j, ∑ i ∈ S, (x i j - m j) = 0)
    (hpos : ∀ i ∈ S, 0 ≤ supportScore x m (1 / S.card) v i)
    (hsign : ∀ i, i ∉ S → supportScore x m (1 / S.card) v i ≤ 0)
    (hsys : SmallSystem x y m S r v) :
    ∃ w : FinDist I,
      (∀ i ∈ S, w.pmf i = supportScore x m (1 / S.card) v i) ∧
      (∀ i, i ∉ S → w.pmf i = 0) ∧ IsFit x y r w 0 := by
  obtain ⟨w, hon, hoff⟩ := exists_finDist_supportScore x m S hS v hmean hpos
  exact ⟨w, hon, hoff, isFit_of_smallSystem x y m S hr (1 / S.card) v w
    hx hy hmean hon hoff hsign hsys⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
