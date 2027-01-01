/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimizing a quadratic plus linear function over a convex set

Let `Q` be a quadratic form and `c` a linear functional on a real vector space. The function
`Q + c` has the exact expansion

`(Q y + c y) - (Q x + c x) = slope Q c x (y - x) + Q (y - x)`,

where `slope Q c x = polar Q x + c` is its derivative at `x` (`hasLineDerivAt_add`). First-order
conditions, error bounds, and the full set of minimizers on a convex set all follow from this
identity. No topology, rank condition, or finite dimension is used. Over the convex hull of a set,
the first-order condition needs to be checked at the points of the set only.

## Main definitions

* `QuadraticMap.slope`: the derivative of `Q + c` at a point, as a linear functional.

## Main statements

* `QuadraticMap.isMinOn_add_iff`: on a convex set where `Q` is nonnegative along feasible
  differences, a point is optimal iff every feasible direction has nonnegative slope.
* `QuadraticMap.add_le_add_of_le_slope`: a lower bound on feasible slopes bounds both the excess of
  the objective and the `Q`-distance to any competitor.
* `QuadraticMap.isMinOn_iff_of_isMinOn`: given one minimizer, the others are the points of the set
  that differ from it by a null vector of `Q` and have the same value of `c`. So the minimizer is
  unique when `Q` is positive definite, and it can be unique otherwise.
* `QuadraticMap.isMinOn_convexHull_iff`: over a convex hull, the generating points suffice.
-/

@[expose] public section

namespace QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticMap ℝ V ℝ) (c : V →ₗ[ℝ] ℝ)

/-- The derivative of `Q + c` at `x`, as a linear functional of the direction. -/
def slope (x : V) : V →ₗ[ℝ] ℝ := Q.polarBilin x + c

@[simp] theorem slope_apply (x d : V) : slope Q c x d = polar Q x d + c d := rfl

/-- Exact second-order expansion of a quadratic plus linear function. -/
theorem add_sub_add_eq (x y : V) :
    (Q y + c y) - (Q x + c x) = slope Q c x (y - x) + Q (y - x) := by
  have h := QuadraticMap.map_add Q x (y - x)
  rw [add_sub_cancel] at h
  rw [slope_apply, map_sub, h]
  ring

/-- The slope is the directional derivative of `Q + c`. -/
theorem hasLineDerivAt_add (x d : V) :
    HasLineDerivAt ℝ (fun z ↦ Q z + c z) (slope Q c x d) x d := by
  have h (s : ℝ) : Q (x + s • d) + c (x + s • d) = Q x + c x + slope Q c x d * s + Q d * s ^ 2 := by
    have := add_sub_add_eq Q c x (x + s • d)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, QuadraticMap.map_smul, smul_eq_mul] at this
    linear_combination this
  rw [HasLineDerivAt]
  simp only [h]
  convert ((((hasDerivAt_id (0 : ℝ)).const_mul (slope Q c x d)).const_add (Q x + c x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (Q d))) using 1
  · rfl
  · simp

variable {Q c} {K : Set V} {x y : V}

/-- A null vector of a semidefinite form is orthogonal to every vector. -/
theorem polar_eq_zero_of_map_eq_zero (hQ : ∀ v, 0 ≤ Q v) {d : V} (hd : Q d = 0) (x : V) :
    polar Q x d = 0 := by
  have h (s : ℝ) : 0 ≤ Q x + s * polar Q x d := by
    have := hQ (x + s • d)
    rwa [QuadraticMap.map_add Q, QuadraticMap.map_smul, hd, smul_zero, add_zero,
      QuadraticMap.polar_smul_right, smul_eq_mul] at this
  by_contra h0
  have := h (-(Q x + 1) / polar Q x d)
  rw [div_mul_cancel₀ _ h0] at this
  linarith

/-- At a minimizer over a convex set, no feasible direction has negative slope.
The form `Q` may be indefinite. -/
theorem slope_nonneg_of_isMinOn (hK : Convex ℝ K) (hx : x ∈ K)
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) : 0 ≤ slope Q c x (y - x) := by
  by_contra! hneg
  set d := y - x with hd
  set p := -slope Q c x d with hp
  have hp0 : 0 < p := by linarith
  set s := p / (p + |Q d|) with hs
  have hden : 0 < p + |Q d| := by positivity
  have hs0 : 0 < s := div_pos hp0 hden
  have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith [abs_nonneg (Q d)])
  have hmem : x + s • d ∈ K := hK.add_smul_sub_mem hx hy ⟨hs0.le, hs1⟩
  have hmin : Q x + c x ≤ Q (x + s • d) + c (x + s • d) := h hmem
  have he := add_sub_add_eq Q c x (x + s • d)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, QuadraticMap.map_smul, smul_eq_mul] at he
  have hsp : s * (p + |Q d|) = p := div_mul_cancel₀ _ hden.ne'
  have h1 : 0 ≤ s * (-p + s * Q d) := by
    have : slope Q c x d = -p := by rw [hp, neg_neg]
    rw [this] at he
    linarith
  have h2 : 0 ≤ -p + s * Q d := (mul_nonneg_iff_of_pos_left hs0).1 h1
  have h3 : s * Q d ≤ s * |Q d| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
  linarith [mul_pos hs0 hp0]

/-- First-order characterization of minimizers over a convex set. Semidefiniteness of `Q` is
required only along feasible differences. -/
theorem isMinOn_add_iff (hK : Convex ℝ K) (hx : x ∈ K) (hQ : ∀ y ∈ K, 0 ≤ Q (y - x)) :
    IsMinOn (fun z ↦ Q z + c z) K x ↔ ∀ y ∈ K, 0 ≤ slope Q c x (y - x) := by
  refine ⟨fun h y hy ↦ slope_nonneg_of_isMinOn hK hx h hy, fun h y hy ↦ ?_⟩
  change Q x + c x ≤ Q y + c y
  linarith [add_sub_add_eq Q c x y, h y hy, hQ y hy]

/-- A computable certificate. If every feasible slope at `x` is at least `-ε`, the objective at `x`
exceeds that at any feasible `y` by at most `ε`, less their `Q`-distance. -/
theorem add_le_add_of_le_slope {ε : ℝ} (h : -ε ≤ slope Q c x (y - x)) :
    Q x + c x + Q (y - x) ≤ Q y + c y + ε := by
  linarith [add_sub_add_eq Q c x y]

/-- The excess of the objective over its minimum bounds the `Q`-distance to a minimizer. -/
theorem map_sub_le_of_isMinOn (hK : Convex ℝ K) (hx : x ∈ K)
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) :
    Q (y - x) ≤ (Q y + c y) - (Q x + c x) := by
  linarith [add_sub_add_eq Q c x y, slope_nonneg_of_isMinOn hK hx h hy]

/-- **All minimizers, given one.** Let `x` minimize `Q + c` over a convex set, with `Q` nonnegative
along feasible differences. Another point of the set is a minimizer iff both the slope toward it
and its `Q`-distance vanish. -/
theorem isMinOn_iff_slope_eq_zero (hK : Convex ℝ K) (hx : x ∈ K) (hQ : ∀ z ∈ K, 0 ≤ Q (z - x))
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) :
    IsMinOn (fun z ↦ Q z + c z) K y ↔ slope Q c x (y - x) = 0 ∧ Q (y - x) = 0 := by
  have h1 := slope_nonneg_of_isMinOn hK hx h hy
  have h2 := hQ y hy
  have h3 := add_sub_add_eq Q c x y
  constructor
  · intro h'
    have h4 : Q y + c y ≤ Q x + c x := h' hx
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h4, h5⟩ z hz
    have h6 : Q x + c x ≤ Q z + c z := h hz
    change Q y + c y ≤ Q z + c z
    linarith

/-- **All minimizers, given one,** for a semidefinite form: the points of the set that differ from
it by a null vector of `Q` and have the same value of the linear function. -/
theorem isMinOn_iff_of_isMinOn (hQ : ∀ v, 0 ≤ Q v) (hK : Convex ℝ K) (hx : x ∈ K)
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) :
    IsMinOn (fun z ↦ Q z + c z) K y ↔ Q (y - x) = 0 ∧ c y = c x := by
  rw [isMinOn_iff_slope_eq_zero hK hx (fun _ _ ↦ hQ _) h hy, and_comm]
  refine and_congr_right fun h0 ↦ ?_
  rw [slope_apply, polar_eq_zero_of_map_eq_zero hQ h0, zero_add, map_sub, sub_eq_zero]

/-- Over the convex hull of a set, only the directions toward its points need to be checked. -/
theorem isMinOn_convexHull_iff {S : Set V} (hx : x ∈ convexHull ℝ S)
    (hQ : ∀ y ∈ convexHull ℝ S, 0 ≤ Q (y - x)) :
    IsMinOn (fun z ↦ Q z + c z) (convexHull ℝ S) x ↔ ∀ s ∈ S, 0 ≤ slope Q c x (s - x) := by
  rw [isMinOn_add_iff (convex_convexHull ℝ S) hx hQ]
  refine ⟨fun h s hs ↦ h s (subset_convexHull ℝ S hs), fun h y hy ↦ ?_⟩
  have hsub : convexHull ℝ S ⊆ {z | slope Q c x x ≤ slope Q c x z} :=
    convexHull_min (fun s hs ↦ 
      sub_nonneg.1 ((h s hs).trans_eq (map_sub _ _ _)))
      (convex_halfSpace_ge (slope Q c x).isLinear _)
  rw [map_sub, sub_nonneg]
  exact hsub hy

end QuadraticMap
