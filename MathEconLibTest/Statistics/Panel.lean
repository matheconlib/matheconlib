/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Statistics.Panel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Public panel regression interface

These checks pin the signatures of the within theorem and apply it to three panels.

* In a balanced panel, one regressor varies over time and the other does not. The slope of the first
  is identified, and the coefficient of the second is unrestricted.
* In an unbalanced panel, units are observed two, three, and one times. The slope weights each unit
  by its within-unit variation, and the unit observed once has no influence.
* In a panel where no unit is observed twice and one is never observed, every target coefficient
  solves the regression.
-/

set_option linter.privateModule false

open MathEconLib.Statistics.LinearRegression MathEconLib.Statistics.Panel
open scoped Finset

section Signatures

variable {R I T B : Type*} [Fintype R] [AddCommGroup B] [Module ℝ B] (unit : R → I)

noncomputable example : (ℝ × (I → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ R := controls unit

example (a : ℝ × (I → ℝ)) (r : R) : controls unit a r = a.1 + a.2 (unit r) :=
  controls_apply unit a r

example (c : ℝ) : (c, fun _ ↦ -c) ∈ (controls unit).ker := shift_mem_ker unit c

noncomputable example : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R := unitDemean unit

example : unitDemean unit = residualMaker (controls unit) := rfl

variable [DecidableEq I]

example (y : EuclideanSpace ℝ R) (i : I) :
    unitMean unit y i = (∑ r with unit r = i, y r) / #{r | unit r = i} := rfl

example [Fintype I] [Fintype T] (y : EuclideanSpace ℝ (I × T)) (i : I) :
    unitMean Prod.fst y i = (∑ t, y (i, t)) / Fintype.card T :=
  unitMean_fst y i

example (y : EuclideanSpace ℝ R) (r : R) :
    unitDemean unit y r = y r - unitMean unit y (unit r) :=
  unitDemean_apply unit y r

/-- The demeaned design and outcome need not be constructed by hand. -/
example (X : B →ₗ[ℝ] EuclideanSpace ℝ R) (y : EuclideanSpace ℝ R) :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X) y =
      leastSquaresCoeffs ((unitDemean unit).toLinearMap.comp X) (unitDemean unit y) :=
  image_snd_leastSquaresCoeffs_controls unit (fun b ↦ unitDemean_apply unit (X b))
    (unitDemean_apply unit y)

variable {X W : B →ₗ[ℝ] EuclideanSpace ℝ R} {y v : EuclideanSpace ℝ R}
  (hW : ∀ b r, W b r = X b r - unitMean unit (X b) (unit r))
  (hv : ∀ r, v r = y r - unitMean unit y (unit r))

include hW hv

example (b : B) :
    (∃ a, IsLeastSquaresCoeff ((controls unit).coprod X) y (a, b)) ↔ IsLeastSquaresCoeff W v b :=
  within_iff unit hW hv b

example : Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X) y = leastSquaresCoeffs W v :=
  image_snd_leastSquaresCoeffs_controls unit hW hv

example {a : ℝ × (I → ℝ)} {b : B}
    (h : IsLeastSquaresCoeff ((controls unit).coprod X) y (a, b)) :
    y - (controls unit).coprod X (a, b) = v - W b :=
  residual_eq_within unit hW hv h

end Signatures

/-- The design with regressor columns `x₁` and `x₂`. -/
private noncomputable def twoColumns {R : Type*} [Fintype R] (x₁ x₂ : R → ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ R where
  toFun b := WithLp.toLp 2 fun r ↦ b.1 * x₁ r + b.2 * x₂ r
  map_add' b c := by ext; simp; ring
  map_smul' c b := by ext; simp; ring

namespace BalancedPanel

/-! Two units are observed at two dates. The first regressor varies over time, and the second is the
unit, which does not. -/

private abbrev Row := Fin 2 × Fin 2

private noncomputable def design : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ Row :=
  twoColumns (fun r ↦ !![0, 2; 1, 3] r.1 r.2) fun r ↦ (r.1 : ℕ)

private noncomputable def outcome : EuclideanSpace ℝ Row :=
  WithLp.toLp 2 fun r ↦ !![2, 10; 6, 18] r.1 r.2

/-- After demeaning, the time-invariant regressor is zero. -/
private noncomputable def demeanedDesign : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ Row :=
  twoColumns (fun r ↦ !![-1, 1; -1, 1] r.1 r.2) 0

private noncomputable def demeanedOutcome : EuclideanSpace ℝ Row :=
  WithLp.toLp 2 fun r ↦ !![-4, 4; -6, 6] r.1 r.2

private theorem demeanedDesign_apply (b : ℝ × ℝ) (r : Row) :
    demeanedDesign b r = design b r - unitMean Prod.fst (design b) r.1 := by
  obtain ⟨i, t⟩ := r
  rw [unitMean_fst]
  fin_cases i <;> fin_cases t <;>
    simp [design, demeanedDesign, twoColumns, Fin.sum_univ_two] <;> ring

private theorem demeanedOutcome_apply (r : Row) :
    demeanedOutcome r = outcome r - unitMean Prod.fst outcome r.1 := by
  obtain ⟨i, t⟩ := r
  rw [unitMean_fst]
  fin_cases i <;> fin_cases t <;> norm_num [outcome, demeanedOutcome, Fin.sum_univ_two]

private theorem coefficient_set :
    Prod.snd '' leastSquaresCoeffs ((controls Prod.fst).coprod design) outcome = {b | b.1 = 5} := by
  rw [image_snd_leastSquaresCoeffs_controls _ demeanedDesign_apply demeanedOutcome_apply]
  ext b
  change demeanedOutcome - demeanedDesign b ∈ demeanedDesign.rangeᗮ ↔ b.1 = 5
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hb
    have := hb _ (demeanedDesign.mem_range_self (1, 0))
    norm_num [demeanedDesign, demeanedOutcome, twoColumns, PiLp.inner_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] at this
    linarith
  · rintro hb _ ⟨c, rfl⟩
    norm_num [demeanedDesign, demeanedOutcome, twoColumns, hb, PiLp.inner_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The slope is 5 whatever coefficient the time-invariant regressor gets. -/
example (c : ℝ) :
    ∃ a, IsLeastSquaresCoeff ((controls Prod.fst).coprod design) outcome (a, (5, c)) := by
  have h : ((5, c) : ℝ × ℝ) ∈ {b : ℝ × ℝ | b.1 = 5} := rfl
  rw [← coefficient_set] at h
  obtain ⟨⟨a, _⟩, ha, rfl⟩ := h
  exact ⟨a, ha⟩

/-- Every solution has the same residual. -/
example {a : ℝ × (Fin 2 → ℝ)} {b : ℝ × ℝ}
    (h : IsLeastSquaresCoeff ((controls Prod.fst).coprod design) outcome (a, b)) (r : Row) :
    (outcome - (controls Prod.fst).coprod design (a, b)) r = !![1, -1; -1, 1] r.1 r.2 := by
  have hb : b ∈ Prod.snd '' leastSquaresCoeffs ((controls Prod.fst).coprod design) outcome :=
    ⟨(a, b), h, rfl⟩
  rw [coefficient_set, Set.mem_ofPred_eq] at hb
  rw [residual_eq_within _ demeanedDesign_apply demeanedOutcome_apply h]
  obtain ⟨i, t⟩ := r
  fin_cases i <;> fin_cases t <;>
    norm_num [demeanedDesign, demeanedOutcome, twoColumns, hb]

/-- The controls are redundant. Moving a constant from the unit dummies to the intercept gives
another solution with the same target coefficients. -/
example {a : ℝ × (Fin 2 → ℝ)} {b : ℝ × ℝ} (c : ℝ)
    (h : IsLeastSquaresCoeff ((controls Prod.fst).coprod design) outcome (a, b)) :
    IsLeastSquaresCoeff ((controls Prod.fst).coprod design) outcome
      (a + (c, fun _ ↦ -c), b) := by
  have hc : controls (Prod.fst : Row → Fin 2) (c, fun _ ↦ -c) = 0 := shift_mem_ker _ c
  simpa only [IsLeastSquaresCoeff, LinearMap.coprod_apply, map_add, hc, add_zero] using h

end BalancedPanel

namespace UnbalancedPanel

/-! Unit 0 is observed twice, unit 1 three times, and unit 2 once. The slope is 7 within unit 0 and
2 within unit 1. The within-unit sums of squared regressor deviations are 2 and 8. They weight the
two slopes, so the pooled slope is `(2 * 7 + 8 * 2) / (2 + 8) = 3`. -/

private def unit : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 2]

private noncomputable def column (x : Fin 6 → ℝ) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toSpanSingleton ℝ _ (WithLp.toLp 2 x)

private noncomputable def design : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) := column ![0, 2, 0, 2, 4, 10]

private noncomputable def outcome : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 15, 0, 4, 8, 100]

private noncomputable def demeanedDesign : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  column ![-1, 1, -2, 0, 2, 0]

private noncomputable def demeanedOutcome : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-7, 7, -4, 0, 4, 0]

private theorem sum_unit (f : Fin 6 → ℝ) (i : Fin 3) :
    ∑ r with unit r = i, f r = ![f 0 + f 1, f 2 + f 3 + f 4, f 5] i := by
  rw [Finset.sum_filter]
  fin_cases i <;> simp [unit, Fin.sum_univ_succ]
  ring

private theorem card_unit (i : Fin 3) : #{r | unit r = i} = ![2, 3, 1] i := by
  fin_cases i <;> decide

private theorem coefficient_set :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod design) outcome = {3} := by
  rw [image_snd_leastSquaresCoeffs_controls (W := demeanedDesign) (v := demeanedOutcome)]
  · ext b
    change demeanedOutcome - demeanedDesign b ∈ demeanedDesign.rangeᗮ ↔ b = 3
    rw [Submodule.mem_orthogonal']
    constructor
    · intro hb
      have := hb _ (demeanedDesign.mem_range_self 1)
      norm_num [demeanedDesign, demeanedOutcome, column, PiLp.inner_apply,
        Fin.sum_univ_succ] at this
      linarith
    · rintro rfl _ ⟨c, rfl⟩
      norm_num [demeanedDesign, demeanedOutcome, column, PiLp.inner_apply, Fin.sum_univ_succ]
      ring
  · intro b r
    rw [unitMean, sum_unit, card_unit]
    fin_cases r <;> simp [design, demeanedDesign, column, unit] <;> ring
  · intro r
    rw [unitMean, sum_unit, card_unit]
    fin_cases r <;> norm_num [outcome, demeanedOutcome, unit]

end UnbalancedPanel

namespace SingletonPanel

/-! Units 0 and 1 are observed once, and unit 2 is never observed. -/

private def unit : Fin 2 → Fin 3 := Fin.castSucc

private theorem unitMean_unit (y : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    unitMean unit y (unit r) = y r := by
  have h : ({s | unit s = unit r} : Finset (Fin 2)) = {r} := by
    ext s
    simp [unit]
  simp [unitMean, h]

/-- The unit that is never observed has mean zero by convention. -/
example (y : EuclideanSpace ℝ (Fin 2)) : unitMean unit y 2 = 0 := by
  have h : ({s | unit s = 2} : Finset (Fin 2)) = ∅ := by decide
  simp [unitMean, h]

/-- With no variation within units, the regression does not restrict the target coefficients. -/
example {B : Type*} [AddCommGroup B] [Module ℝ B] (X : B →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X) y = Set.univ := by
  rw [image_snd_leastSquaresCoeffs_controls (W := 0) (v := 0) unit
    (by simp [unitMean_unit]) (by simp [unitMean_unit])]
  ext b
  simp [leastSquaresCoeffs, IsLeastSquaresCoeff]

end SingletonPanel
