/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Identification.Linear
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Computing a target from weights on the observed moments

A linear target is identified when some weights on the observed moments reproduce it for every
coefficient. Two familiar kinds of weights are of this form. In both, the moments are feasible and
the unknown function is unrestricted.

* **Covariate cells.** The unknown is an outcome regression `b`. The data give the moments
  `s x * b x`, where `s x` is the mass of cell `x` in the population that reveals the outcome. An
  average with weights `w` is identified exactly when the source covers every cell with nonzero
  weight, and inverse-probability weights represent it. The augmented evaluation is the population
  AIPW formula, whose exact error is a product of the two nuisance errors in each cell.
* **Instruments.** The unknown is a structural function `h` of the treatment `D`, and the model is
  the conditional moment equation `E[Y | Z] = E[h(D) | Z]`. It holds, for example, when
  `Y = h(D) + U` with `E[U | Z] = 0`. A contrast of `h` can be identified although `h` is not.

All statements concern population moments. The causal interpretation of the cell example needs
further assumptions, such as exchangeability within cells. In the instrument example, exclusion and
independence of the instrument do not by themselves imply the moment equation when treatment effects
are heterogeneous. The contrast is therefore one of the structural function, and not an average
effect in a model with unrestricted potential outcomes.

## References

* James M. Robins, Andrea Rotnitzky, and Lue Ping Zhao (1994), *Estimation of Regression
  Coefficients When Some Regressors Are Not Always Observed*, *Journal of the American Statistical
  Association* **89**(427), 846–866.
  [DOI: 10.1080/01621459.1994.10476818](https://doi.org/10.1080/01621459.1994.10476818).
  Background for the augmented inverse-probability-weighted formula.
* Thomas A. Severini and Gautam Tripathi (2012), *Efficiency Bounds for Estimating Linear
  Functionals of Nonparametric Regression Models with Endogenous Regressors*, *Journal of
  Econometrics* **170**(2), 491–498.
  [DOI: 10.1016/j.jeconom.2012.05.018](https://doi.org/10.1016/j.jeconom.2012.05.018).
  Background for identified functionals of an unidentified structural function.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.DualRepresentation

open MathEconLib.Identification Matrix

section Cells

variable {X : Type*} [Fintype X]

/-- The weighted total of a function on the cells, as a linear map. -/
def total (w : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ w

theorem total_apply (w b : X → ℝ) : total w b = ∑ x, w x * b x := rfl

omit [Fintype X] in
/-- The observed outcome moments, when cell `x` has mass `s x` in the source. -/
def cellMoments (s : X → ℝ) : (X → ℝ) →ₗ[ℝ] X → ℝ where
  toFun b x := s x * b x
  map_add' b b' := by ext x; exact mul_add _ _ _
  map_smul' r b := by ext x; exact mul_left_comm _ _ _

/-- Weights `ρ` represent the target `w` as soon as they rebalance the source cells. -/
theorem total_comp_cellMoments {w s ρ : X → ℝ} (h : ∀ x, ρ x * s x = w x) :
    total ρ ∘ₗ cellMoments s = total w := by
  refine LinearMap.ext fun b => Finset.sum_congr rfl fun x _ => ?_
  change ρ x * (s x * b x) = w x * b x
  rw [← mul_assoc, h x]

/-- Overlap is the identification condition: the source must cover every cell the target weights. -/
theorem total_identified_iff (w s p : X → ℝ) (hp : ∃ b, cellMoments s b = p) :
    IsPointIdentified Set.univ (cellMoments s) (total w) p ↔ ∀ x, s x = 0 → w x = 0 := by
  classical
  rw [isPointIdentified_linear_iff_exists_comp_eq _ _ _ hp]
  constructor
  · rintro ⟨q, hq⟩ x hx
    have h0 : cellMoments s (Pi.single x 1) = 0 := by
      ext z
      by_cases hz : z = x
      · subst hz; simp [cellMoments, hx]
      · simp [cellMoments, hz]
    have h := LinearMap.congr_fun hq (Pi.single x 1)
    rw [LinearMap.comp_apply, h0, map_zero] at h
    simpa [total_apply, Pi.single_apply] using h.symm
  · intro h
    refine ⟨total fun x => w x / s x, total_comp_cellMoments fun x => ?_⟩
    by_cases hx : s x = 0
    · rw [hx, mul_zero, h x hx]
    · exact div_mul_cancel₀ _ hx

/-- The exact population AIPW error for an arm mean standardized over the target cells. Cell `x` has
mass `c x`, true propensity `e x`, and true regression `b x`. The candidates are `e'` and `m`. The
error is zero if, in every target cell, at least one candidate is correct.

The probability interpretation uses positive propensities on the cells with `c x ≠ 0`. Nonzero true
propensities there give the exact dual used in the proof. The algebraic identity alone would only
need the candidate `e'` to be nonzero there. -/
theorem aipw_error (c e e' b m : X → ℝ) (he : ∀ x, c x ≠ 0 → e x ≠ 0)
    (he' : ∀ x, c x ≠ 0 → e' x ≠ 0) :
    ∑ x, c x * (m x + e x * (b x - m x) / e' x) - ∑ x, c x * b x =
      ∑ x, c x * ((e' x - e x) * (m x - b x) / e' x) := by
  have hq₀ : total (fun x => (e x)⁻¹) ∘ₗ cellMoments (fun x => c x * e x) = total c :=
    total_comp_cellMoments fun x => by
      by_cases hc : c x = 0
      · simp [hc]
      · field_simp [he x hc]
  calc
    _ = total c m + total (fun x => (e' x)⁻¹)
          (cellMoments (fun x => c x * e x) b - cellMoments (fun x => c x * e x) m) -
        total c b := by
      congr 1
      change _ = ∑ x, c x * m x + ∑ x, (e' x)⁻¹ * (c x * e x * b x - c x * e x * m x)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := augmented_sub_eq_of_comp_eq hq₀ _ b m
    _ = _ := by
      change ∑ x, (e x)⁻¹ * (c x * e x * (m x - b x)) -
        ∑ x, (e' x)⁻¹ * (c x * e x * (m x - b x)) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hc : c x = 0
      · simp [hc]
      · have h := he x hc
        have h' := he' x hc
        field_simp

end Cells

section Instrument

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- In the model `E[Y | Z] = E[h(D) | Z]`, a target with weights `l` is identified exactly when some
signed weights `q` on the conditional means satisfy `q ᵥ* P = l`. The target is then
`∑ z, q z * p z`. The rows index the instrument values with positive mass. Row `z` of `P` is the
distribution of the treatment given `Z = z`, and `p z` is the mean outcome given `Z = z`. In a
population expectation, the multiplier on `Y` is `q z / Pr(Z = z)`. -/
theorem instrument_identified_iff (P : Matrix Z X ℝ) (l : X → ℝ) (p : Z → ℝ)
    (hp : ∃ h, P.mulVecLin h = p) :
    IsPointIdentified Set.univ P.mulVecLin (total l) p ↔ ∃ q : Z → ℝ, q ᵥ* P = l := by
  classical
  rw [isPointIdentified_linear_iff_exists_comp_eq _ _ _ hp]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨fun z => q (Pi.single z 1), funext fun x => ?_⟩
    have h := LinearMap.congr_fun hq (Pi.single x 1)
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.pi_apply_eq_sum_univ] at h
    have hs (z : Z) : (fun j => if z = j then (1 : ℝ) else 0) = Pi.single z 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simp only [hs] at h
    simpa [total_apply, vecMul, dotProduct, mul_comm, Pi.single_apply] using h
  · rintro ⟨q, rfl⟩
    refine ⟨total q, LinearMap.ext fun h => ?_⟩
    exact dotProduct_mulVec q P h

/-- A binary instrument and a treatment with values 0, 1, and 2. The treatment is 0 or 1 with equal
probability at the first instrument value, and 1 or 2 with equal probability at the second. -/
def firstStage : Matrix (Fin 2) (Fin 3) ℝ := !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2]

/-- Twice the difference of the two conditional outcome means is the contrast `h 2 - h 0`, for any
structural function `h` that satisfies the moment equation. -/
theorem contrast_value (p : Fin 2 → ℝ) (hp : ∃ h, firstStage.mulVecLin h = p) :
    identifiedSet Set.univ firstStage.mulVecLin (fun h => h 2 - h 0) p = {2 * (p 1 - p 0)} := by
  have hq : total ![-2, 2] ∘ₗ firstStage.mulVecLin = total ![-1, 0, 1] := by
    refine LinearMap.ext fun h => ?_
    simp [total_apply, firstStage, dotProduct, Fin.sum_univ_succ]
    ring
  have h := identifiedSet_eq_singleton_of_comp_eq hq (M := Set.univ) (p := p) (by simpa using hp)
  have hL : (total ![-1, 0, 1] : (Fin 3 → ℝ) → ℝ) = fun h => h 2 - h 0 := by
    ext h
    simp [total_apply, Fin.sum_univ_succ]
    ring
  rw [← hL, h]
  congr 1
  simp [total_apply, Fin.sum_univ_succ]
  ring

/-- The level of the structural function at 0 is not identified by the same moments. -/
theorem level_not_identified :
    ¬ IsPointIdentified Set.univ firstStage.mulVecLin (fun h => h 0) 0 :=
  not_isPointIdentified_of_ne (m₁ := 0) (m₂ := ![1, -1, 1]) (Set.mem_univ _) (map_zero _)
    (Set.mem_univ _)
    (by ext z; fin_cases z <;> simp [firstStage, mulVec, dotProduct, Fin.sum_univ_succ])
    (by simp)

end Instrument

end MathEconLib.Examples.Econometrics.DualRepresentation
