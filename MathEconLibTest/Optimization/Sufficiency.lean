/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
import MathEconLib

/-!
# Sufficiency of the KKT conditions: applications and boundary cases

* `cobbDouglas`: maximize `x₀ x₁` subject to `x₀ + x₁ ≤ 2` over positive bundles. The objective is
  quasiconcave on the positive orthant but not concave, and it is unbounded on the budget set
  without positivity. The KKT point `(1, 1)` is optimal.
* `pinned`: maximize `x` subject to `x ≤ 0` and `0 ≤ x`. No Slater point exists, but the
  theorem applies.
* `cubic`: maximize `x ^ 3` on `[-1, 1]`. The origin is a KKT point of a quasiconcave program
  and is not a solution, so the nonzero-derivative condition cannot be dropped.
-/

open MathEconLib.Optimization ConstrainedProgram Set

namespace MathEconLibTest.Optimization.Sufficiency

/-! ### Cobb–Douglas utility -/

/-- Cobb–Douglas utility `x₀ x₁` with unit prices and wealth `2`. -/
def cobbDouglas : ConstrainedProgram (Fin 2 → ℝ) Unit Empty where
  objective x := x 0 * x 1
  ineq _ x := 2 - (x 0 + x 1)
  eq := Empty.elim

/-- Strictly positive bundles. -/
def positive : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}

theorem convex_positive : Convex ℝ positive := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · simpa [show b = 1 by linarith] using hy
  · constructor
    · simpa using add_pos_of_pos_of_nonneg (mul_pos ha hx.1) (mul_nonneg hb hy.1.le)
    · simpa using add_pos_of_pos_of_nonneg (mul_pos ha hx.2) (mul_nonneg hb hy.2.le)

theorem quasiconcaveOn_objective : QuasiconcaveOn ℝ positive cobbDouglas.objective := by
  refine quasiconcaveOn_iff_min_le.2 ⟨convex_positive, ?_⟩
  intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  simp only [cobbDouglas, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  -- With `m` the smaller utility, the cross terms satisfy `x₀ y₁ + y₀ x₁ ≥ 2 m`.
  set m := min (x 0 * x 1) (y 0 * y 1) with hm
  have h1 : m ≤ x 0 * x 1 := min_le_left _ _
  have h2 : m ≤ y 0 * y 1 := min_le_right _ _
  have hm0 : 0 < m := lt_min (mul_pos hx0 hx1) (mul_pos hy0 hy1)
  have hcross : 2 * m ≤ x 0 * y 1 + y 0 * x 1 := by
    have hprod : m * m ≤ (x 0 * y 1) * (y 0 * x 1) := by
      calc m * m ≤ (x 0 * x 1) * (y 0 * y 1) := mul_le_mul h1 h2 hm0.le (by positivity)
        _ = _ := by ring
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (x 0 * y 1 - y 0 * x 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha ha),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hb),
    mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)]

/-- The derivative `v ↦ v₀ + v₁` of utility at `(1, 1)`. -/
def marginal : StrongDual ℝ (Fin 2 → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + ContinuousLinearMap.proj 1

@[simp] theorem marginal_apply (v : Fin 2 → ℝ) : marginal v = v 0 + v 1 := rfl

theorem hasFDerivAt_objective : HasFDerivAt cobbDouglas.objective marginal 1 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (1 : Fin 2 → ℝ)).mul
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (1 : Fin 2 → ℝ))
  refine HasFDerivAt.congr_fderiv (f := cobbDouglas.objective) h ?_
  ext v
  simp [add_comm]

theorem cobbDouglas_isKKTPoint : cobbDouglas.IsKKTPoint 1 Empty.elim 1 where
  feasible := ⟨fun _ ↦ by norm_num [cobbDouglas], fun j ↦ j.elim⟩
  stationary := by
    have h := hasFDerivAt_objective.add (marginal.hasFDerivAt.const_sub 2)
    have heq : cobbDouglas.lagrangian 1 Empty.elim =
        fun x ↦ cobbDouglas.objective x + (2 - marginal x) := by
      funext x
      simp [lagrangian, cobbDouglas]
    rw [heq]
    exact h.congr_fderiv (add_neg_cancel _)
  nonneg _ := zero_le_one
  complementary _ := by norm_num [cobbDouglas]

/-- `(1, 1)` maximizes Cobb–Douglas utility over positive affordable bundles. -/
theorem cobbDouglas_isMaxOn :
    IsMaxOn cobbDouglas.objective (cobbDouglas.feasible ∩ positive) 1 := by
  refine cobbDouglas_isKKTPoint.isMaxOn_of_quasiconcaveOn quasiconcaveOn_objective ?_
    hasFDerivAt_objective.hasFDerivWithinAt ⟨zero_lt_one, zero_lt_one⟩ ?_ (fun _ _ ↦ ?_)
    fun j ↦ j.elim
  · have : Continuous cobbDouglas.objective := by unfold cobbDouglas; fun_prop
    exact this.continuousOn
  · -- A cheaper bundle.
    refine ⟨fun _ ↦ 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · have h := ((AffineMap.const ℝ (Fin 2 → ℝ) (2 : ℝ) -
      (marginal : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap).quasilinearOn convex_positive).2
    exact h

/-- Utility is not concave on positive bundles, so the concave theorem does not apply. -/
theorem not_concaveOn_objective : ¬ ConcaveOn ℝ positive cobbDouglas.objective := by
  intro h
  have h1 : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ positive := ⟨zero_lt_one, zero_lt_one⟩
  have h3 : (fun _ ↦ 3 : Fin 2 → ℝ) ∈ positive := ⟨by norm_num, by norm_num⟩
  have := h.2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [cobbDouglas] at this

/-- Restricting to positive bundles matters: `(-2, -2)` is affordable and has higher utility. -/
example : (1 : Fin 2 → ℝ) ∉ cobbDouglas.solutions := fun h ↦ by
  have hfeas : (fun _ ↦ -2 : Fin 2 → ℝ) ∈ cobbDouglas.feasible :=
    ⟨fun _ ↦ by norm_num [cobbDouglas], fun j ↦ j.elim⟩
  have := isMaxOn_iff.1 ((mem_solutions_iff _).1 h).2 _ hfeas
  norm_num [cobbDouglas] at this

/-! ### No Slater point -/

/-- Maximize `x` subject to `-x ≥ 0` and `x ≥ 0`. -/
def pinned : ConstrainedProgram ℝ Bool Empty where
  objective x := x
  ineq b x := if b then x else -x
  eq := Empty.elim

/-- The Slater condition fails. -/
theorem pinned_not_slater : ¬ ∃ x, ∀ i, 0 < pinned.ineq i x := by
  rintro ⟨x, hx⟩
  have h1 := hx true
  have h2 := hx false
  simp only [pinned, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  linarith

theorem pinned_isKKTPoint : pinned.IsKKTPoint (fun b ↦ if b then 0 else 1) Empty.elim 0 where
  feasible := ⟨fun i ↦ by simp [pinned], fun j ↦ j.elim⟩
  stationary := by
    have : pinned.lagrangian (fun b ↦ if b then 0 else 1) Empty.elim = fun _ ↦ 0 := by
      funext x
      simp [lagrangian, pinned]
    rw [this]
    exact hasFDerivAt_const _ _
  nonneg i := by cases i <;> simp
  complementary i := by simp [pinned]

example : (0 : ℝ) ∈ pinned.solutions := by
  refine pinned_isKKTPoint.mem_solutions_of_quasiconcaveOn_univ (f' := ContinuousLinearMap.id ℝ ℝ)
    monotone_id.quasiconcaveOn continuous_id (hasFDerivAt_id 0) ?_ (fun i ↦ ?_) fun j ↦ j.elim
  · exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using DFunLike.congr_fun h (1 : ℝ))
  · cases i
    · exact Antitone.quasiconcaveOn (f := fun x : ℝ ↦ -x) fun _ _ h ↦ neg_le_neg h
    · exact Monotone.quasiconcaveOn (f := fun x : ℝ ↦ x) fun _ _ h ↦ h

/-! ### A vanishing derivative -/

/-- Maximize `x ^ 3` subject to `1 - x ≥ 0` and `x + 1 ≥ 0`. -/
def cubic : ConstrainedProgram ℝ Bool Empty where
  objective x := x ^ 3
  ineq b x := if b then 1 - x else x + 1
  eq := Empty.elim

theorem cubic_isKKTPoint : cubic.IsKKTPoint 0 Empty.elim 0 where
  feasible := ⟨fun i ↦ by cases i <;> simp [cubic], fun j ↦ j.elim⟩
  stationary := by
    have : cubic.lagrangian 0 Empty.elim = fun x ↦ x ^ 3 := by
      funext x
      simp [lagrangian, cubic]
    rw [this]
    convert (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt using 1
    ext
    simp
  nonneg _ := le_rfl
  complementary _ := by simp

/-- The objective is quasiconcave and the origin is a KKT point, but it is not a solution. -/
example : QuasiconcaveOn ℝ univ cubic.objective ∧ (0 : ℝ) ∉ cubic.solutions := by
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).monotone.quasiconcaveOn, fun h ↦ ?_⟩
  have hfeas : (1 : ℝ) ∈ cubic.feasible :=
    ⟨fun i ↦ by cases i <;> norm_num [cubic], fun j ↦ j.elim⟩
  have := isMaxOn_iff.1 ((mem_solutions_iff _).1 h).2 _ hfeas
  norm_num [cubic] at this

end MathEconLibTest.Optimization.Sufficiency
