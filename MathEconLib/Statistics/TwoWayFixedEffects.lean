/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Statistics.TwoWayContrast
public import MathEconLib.Statistics.LinearRegression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-way fixed effects regression

Regress a table of outcomes on group effects, date effects, and a treatment table, by least squares
with nonnegative cell masses. Masses may be unequal, and a missing cell has mass zero. The design is
a linear map into a Euclidean space, so this is the rank-free regression of
`MathEconLib.Statistics.LinearRegression`, with group and date effects as controls.

The normal equations for the controls say exactly that the mass-weighted residual is a two-way
contrast (`isLeastSquaresCoeff_controls_iff`). Hence the treatment, residualized on group and date
effects and multiplied by the masses, gives weights that remove any additive component of the
outcome. If outcomes are additive up to cell effects, the coefficient, times the residual variation
in the treatment, is a weighted sum of those effects (`coeff_mul_eq`). Some weights on treated cells
may be negative.

Groups and dates are labels, and the treatment table can be any real regressor that is constant
within cells. So the result also covers, for example, a gravity equation with exporter and importer
effects.

No rank condition is used. If the treatment is itself additive, both sides are zero, and the
coefficient is not determined.

## Main definitions

* `TwoWayFixedEffects.cells`: a table as a vector, with cells weighted by their masses.
* `TwoWayFixedEffects.controls`: the design of group and date effects.

## References

* Clément de Chaisemartin and Xavier D'Haultfœuille (2020), *Two-Way Fixed Effects Estimators with
  Heterogeneous Treatment Effects*, American Economic Review **110**(9), 2964–2996, Theorem 1.
  [DOI: 10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169).
-/

@[expose] public section

open MathEconLib.Statistics.LinearRegression
open scoped RealInnerProductSpace

namespace MathEconLib.Statistics.TwoWayFixedEffects

variable {G T : Type*} [Fintype G] [Fintype T]

/-- A table as a vector of cells, scaled so that the squared norm weights cells by the masses `n`.
-/
noncomputable def cells (n : G → T → ℝ) : (G → T → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (G × T) where
  toFun z := WithLp.toLp 2 fun c ↦ √(n c.1 c.2) * z c.1 c.2
  map_add' z z' := by ext c; simp [mul_add]
  map_smul' s z := by ext c; simp [mul_left_comm]

/-- The design of group effects and date effects. -/
noncomputable def controls (n : G → T → ℝ) :
    ((G → ℝ) × (T → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (G × T) :=
  (cells n).comp
    ({ toFun := fun p g t ↦ p.1 g + p.2 t
       map_add' := fun p q ↦ by
        ext g t
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        abel
       map_smul' := fun s p ↦ by
        ext g t
        simp [mul_add] } : ((G → ℝ) × (T → ℝ)) →ₗ[ℝ] G → T → ℝ)

variable {n : G → T → ℝ}

omit [Fintype G] [Fintype T] in
theorem controls_apply (p : (G → ℝ) × (T → ℝ)) :
    controls n p = cells n fun g t ↦ p.1 g + p.2 t := rfl

/-- The inner product of two tables weights cells by their masses. -/
theorem inner_cells (hn : ∀ g t, 0 ≤ n g t) (z z' : G → T → ℝ) :
    ⟪cells n z, cells n z'⟫ = ∑ g, ∑ t, n g t * z g t * z' g t := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [cells, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
  linear_combination (z g t * z' g t) * Real.mul_self_sqrt (hn g t)

/-- Group and date effects fit a table by least squares iff the residual, weighted by the cell
masses, sums to zero within every group and at every date. -/
theorem isLeastSquaresCoeff_controls_iff (hn : ∀ g t, 0 ≤ n g t) {z : G → T → ℝ} {u : G → ℝ}
    {v : T → ℝ} : IsLeastSquaresCoeff (controls n) (cells n z) (u, v) ↔
      IsTwoWayContrast fun g t ↦ n g t * (z g t - (u g + v t)) := by
  have hs : cells n z - controls n (u, v) = cells n fun g t ↦ z g t - (u g + v t) := by
    rw [controls_apply, ← map_sub]
    rfl
  rw [IsLeastSquaresCoeff, hs, Submodule.mem_orthogonal', isTwoWayContrast_iff]
  constructor
  · intro h u' v'
    have := h _ ⟨(u', v'), rfl⟩
    rwa [controls_apply, inner_cells hn] at this
  · rintro h _ ⟨⟨u', v'⟩, rfl⟩
    rw [controls_apply, inner_cells hn]
    exact h u' v'

/-- Every table can be residualized on group and date effects, for any masses. -/
theorem exists_isTwoWayContrast (hn : ∀ g t, 0 ≤ n g t) (z : G → T → ℝ) :
    ∃ (u : G → ℝ) (v : T → ℝ), IsTwoWayContrast fun g t ↦ n g t * (z g t - (u g + v t)) := by
  obtain ⟨⟨u, v⟩, h⟩ := exists_isLeastSquaresCoeff (controls n) (cells n z)
  exact ⟨u, v, (isLeastSquaresCoeff_controls_iff hn).1 h⟩

/-- The residual variation in the treatment is its weighted sum under the weights `n * D'`. For a
binary treatment, the weights on treated cells therefore sum to one after dividing by it. -/
theorem sum_sq_eq {D D' : G → T → ℝ} {u : G → ℝ} {v : T → ℝ}
    (residual : ∀ g t, D' g t = D g t - (u g + v t))
    (contrast : IsTwoWayContrast fun g t ↦ n g t * D' g t) :
    ∑ g, ∑ t, n g t * D' g t ^ 2 = ∑ g, ∑ t, n g t * D' g t * D g t := by
  have h : ∑ g, ∑ t, n g t * D' g t * D g t = ∑ g, ∑ t, n g t * D' g t * D' g t :=
    contrast.sum_smul_congr u v fun g t _ ↦ by rw [residual]; ring
  rw [h]
  exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- **The two-way fixed effects coefficient.** Let `β` be any least-squares
coefficient on the treatment table `D`, with group and date effects as controls. Let `D'` be the
residual of `D` on group and date effects. If outcomes are additive up to the effects `e` in the
observed cells, then `β` times the variation in `D'` is the sum of effects with weights `n * D'`. -/
theorem coeff_mul_eq (hn : ∀ g t, 0 ≤ n g t) {y D D' e : G → T → ℝ} {a : (G → ℝ) × (T → ℝ)} {β : ℝ}
    (fit : IsLeastSquaresCoeff ((controls n).coprod (LinearMap.toSpanSingleton ℝ _ (cells n D)))
      (cells n y) (a, β))
    {u : G → ℝ} {v : T → ℝ} (residual : ∀ g t, D' g t = D g t - (u g + v t))
    (contrast : IsTwoWayContrast fun g t ↦ n g t * D' g t)
    {p : G → ℝ} {q : T → ℝ} (trend : ∀ g t, n g t ≠ 0 → y g t = p g + q t + e g t) :
    β * ∑ g, ∑ t, n g t * D' g t ^ 2 = ∑ g, ∑ t, n g t * D' g t * e g t := by
  have hs : cells n y - (controls n).coprod (LinearMap.toSpanSingleton ℝ _ (cells n D)) (a, β) =
      cells n fun g t ↦ y g t - (a.1 g + a.2 t) - β * D g t := by
    rw [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, controls_apply, ← map_smul,
      ← map_add, ← map_sub]
    congr 1
    ext g t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [IsLeastSquaresCoeff, hs, Submodule.mem_orthogonal'] at fit
  have h1 : ∑ g, ∑ t, n g t * (y g t - (a.1 g + a.2 t) - β * D g t) * D' g t = 0 := by
    have hr : cells n D' = (controls n).coprod (LinearMap.toSpanSingleton ℝ _ (cells n D))
        (-(u, v), 1) := by
      rw [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, one_smul, map_neg,
        controls_apply, ← map_neg, ← map_add]
      congr 1
      ext g t
      simp only [residual, Pi.add_apply, Pi.neg_apply]
      ring
    rw [← inner_cells hn, hr]
    exact fit _ ⟨_, rfl⟩
  have h2 : ∑ g, ∑ t, n g t * D' g t * y g t = ∑ g, ∑ t, n g t * D' g t * e g t :=
    contrast.sum_smul_congr p q fun g t h ↦ trend g t (left_ne_zero_of_mul h)
  have h3 : ∑ g, ∑ t, n g t * D' g t * y g t =
      ∑ g, ∑ t, n g t * D' g t * ((y g t - (a.1 g + a.2 t) - β * D g t) + β * D' g t) :=
    contrast.sum_smul_congr (fun g ↦ a.1 g + β * u g) (fun t ↦ a.2 t + β * v t) fun g t _ ↦ by
      rw [residual]; ring
  rw [← h2, h3, ← zero_add (β * _), ← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end MathEconLib.Statistics.TwoWayFixedEffects
