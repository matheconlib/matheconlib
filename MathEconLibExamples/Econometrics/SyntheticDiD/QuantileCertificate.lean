/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileOptimality
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Computable-form certificates for quantile simplex fits

The minimum-gradient gap bounds both objective error and prediction error.
The radius is a weighted squared donor range. Approximate gradients require an
explicit uniform error bound; these theorems do not certify floating-point output.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Nonempty C] [Fintype K]

/-- A donor attaining the smallest coordinate gradient. -/
noncomputable def best (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : C :=
  Classical.choose (Finite.exists_min (gradient μ x y w))

/-- The chosen donor minimizes the coordinate gradient. -/
theorem best_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (c : C) :
    gradient μ x y w (best μ x y w) ≤ gradient μ x y w c :=
  Classical.choose_spec (Finite.exists_min (gradient μ x y w)) c

/-- The simplex first-order gap, evaluated at a minimum-gradient donor. -/
noncomputable def gap (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : ℝ :=
  w.expect (gradient μ x y w) - gradient μ x y w (best μ x y w)

/-- A minimum-gradient donor realizes the infimum in the simplex optimality gap. -/
theorem gap_eq_simplex (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    gap μ x y w = SimplexLeastSquares.gap (fun c ↦ weightedCurve μ (x c))
      (weightedCurve μ y) (fun _ ↦ 0) (fun _ ↦ 0) w := by
  rw [gap, SimplexLeastSquares.gap, ← gradient_eq_partialDeriv]
  exact congrArg (w.expect (gradient μ x y w) - ·) (le_antisymm (le_ciInf (best_le μ x y w))
    (ciInf_le (Set.finite_range _).bddBelow (best μ x y w)))

/-- The certificate bounds improvement relative to every feasible fit. -/
theorem loss_gap_le_gap (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) : loss μ x y w - loss μ x y v ≤ gap μ x y w := by
  rw [loss_eq_simplex, loss_eq_simplex, gap_eq_simplex, sub_le_iff_le_add']
  exact SimplexLeastSquares.loss_le_add_gap (fun _ ↦ le_rfl) v

/-- The gap is always nonnegative. -/
theorem gap_nonneg (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : 0 ≤ gap μ x y w := by
  simpa only [sub_self] using loss_gap_le_gap μ x y w w

/-- A vanishing certificate is equivalent to exact global optimality. -/
theorem isFit_iff_gap_zero (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : IsFit μ x y w ↔ gap μ x y w = 0 := by
  rw [isFit_iff_simplex, gap_eq_simplex]
  exact SimplexLeastSquares.forall_loss_le_iff_gap_eq_zero fun _ ↦ le_rfl

/-- The gap controls prediction distance from every exact optimum. -/
theorem fit_distance_le_gap (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) (hv : IsFit μ x y v) : distanceSq μ x w v ≤ gap μ x y w :=
  (fit_distance_le μ x y w v hv).trans (loss_gap_le_gap μ x y w v)

/-- Weighted squared donor range, bounding every pair of simplex predictions. -/
noncomputable def radius (μ : FinDist K) (x : C → K → ℝ) : ℝ :=
  ∑ k, μ.pmf k *
    (Finset.univ.sup' Finset.univ_nonempty (fun c ↦ x c k) -
      Finset.univ.inf' Finset.univ_nonempty (fun c ↦ x c k))^2

omit [Fintype K] in
private theorem barycenter_bounds (x : C → K → ℝ) (w : FinDist C) (k : K) :
    Finset.univ.inf' Finset.univ_nonempty (fun c ↦ x c k) ≤ barycenter w x k ∧
    barycenter w x k ≤ Finset.univ.sup' Finset.univ_nonempty (fun c ↦ x c k) := by
  constructor
  · calc
      _ = w.expect (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty (fun c ↦ x c k)) :=
        (w.expect_const _).symm
      _ ≤ _ := w.expect_mono _ _ fun c ↦ Finset.inf'_le _ (Finset.mem_univ c)
  · calc
      _ ≤ w.expect (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty (fun c ↦ x c k)) :=
        w.expect_mono _ _ fun c ↦ Finset.le_sup' _ (Finset.mem_univ c)
      _ = _ := w.expect_const _

/-- The range radius bounds squared prediction distance without full rank. -/
theorem distanceSq_le_radius (μ : FinDist K) (x : C → K → ℝ)
    (v w : FinDist C) : distanceSq μ x v w ≤ radius μ x := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg k)
  obtain ⟨hvl, hvu⟩ := barycenter_bounds x v k
  obtain ⟨hwl, hwu⟩ := barycenter_bounds x w k
  set R := Finset.univ.sup' Finset.univ_nonempty (fun c ↦ x c k) -
    Finset.univ.inf' Finset.univ_nonempty (fun c ↦ x c k)
  have hp : 0 ≤ R - (barycenter v x k - barycenter w x k) := by dsimp [R]; linarith
  have hm : 0 ≤ R + (barycenter v x k - barycenter w x k) := by dsimp [R]; linarith
  have hh := mul_nonneg hp hm
  change (barycenter v x k - barycenter w x k)^2 ≤ R^2
  nlinarith

/-- Uniform coordinate error δ requires a 2δ padding of the computed gradient gap. -/
theorem gap_le_approx_gap (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (g : C → ℝ) (a : C) (δ : ℝ)
    (ha : ∀ c, g a ≤ g c) (hδ : ∀ c, |g c - gradient μ x y w c| ≤ δ) :
    gap μ x y w ≤ w.expect g - g a + 2 * δ := by
  have he := w.abs_expect_sub_le_of_forall g (gradient μ x y w) hδ
  have hb := hδ (best μ x y w)
  have ha' := ha (best μ x y w)
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  unfold gap
  linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
