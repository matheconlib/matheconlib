/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.SelectionBias

/-!
# Independent coverage indicators under selection

Two equally likely, independent binary indicators may represent two independent
claims, outages, or customer needs. Recording only rows with at least one
indicator active changes their covariance from zero to minus one ninth.
A common-shock law gives the contrasting dependent example.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.SelectionBias

/-- The recorded sample contains at least one active indicator. -/
def selected : Set (Fin 2 × Fin 2) := {x | x ≠ (0, 0)}

instance : DecidablePred (· ∈ selected) := fun x ↦
  inferInstanceAs (Decidable (x ≠ (0, 0)))

/-- First indicator, interpreted as a unit payoff. -/
def leftGain (x : Fin 2 × Fin 2) : ℝ := if x.1 = 1 then 1 else 0

/-- Second indicator, interpreted as a unit payoff. -/
def rightGain (x : Fin 2 × Fin 2) : ℝ := if x.2 = 1 then 1 else 0

/-- A fair joint product law. -/
noncomputable def fair : FinDist (Fin 2 × Fin 2) := FinDist.uniform

theorem left_off : ∀ x ∉ selected, leftGain x = 0 := by
  intro x hx
  have h : x = (0, 0) := by simpa [selected] using hx
  simp [h, leftGain]

theorem right_off : ∀ x ∉ selected, rightGain x = 0 := by
  intro x hx
  have h : x = (0, 0) := by simpa [selected] using hx
  simp [h, rightGain]

theorem fair_mass : fair.probEvent selected = 3 / 4 := by
  rw [FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, fair, selected, FinDist.uniform_apply]

theorem fair_pos : 0 < fair.probEvent selected := by rw [fair_mass]; norm_num

theorem fair_left : fair.expect leftGain = 1 / 2 := by
  rw [FinDist.expect_eq_sum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, fair, leftGain, FinDist.uniform_apply, smul_eq_mul]

theorem fair_right : fair.expect rightGain = 1 / 2 := by
  rw [FinDist.expect_eq_sum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, fair, rightGain, FinDist.uniform_apply, smul_eq_mul]

theorem fair_factorized : ∀ x : Fin 2 × Fin 2, fair x =
    (FinDist.uniform : FinDist (Fin 2)) x.1 * (FinDist.uniform : FinDist (Fin 2)) x.2 := by
  intro x
  norm_num [fair, FinDist.uniform_apply]

theorem fair_uncorrelated :
    fair.expect (fun x ↦ leftGain x * rightGain x) =
      fair.expect leftGain * fair.expect rightGain := by
  exact fair.expect_pair_mul_eq_mul_expect_of_factorized
    FinDist.uniform FinDist.uniform fair_factorized
    (fun x ↦ if x = 1 then 1 else 0) (fun x ↦ if x = 1 then 1 else 0)

theorem fair_selected_left : (fair.conditionalOn selected fair_pos).expect leftGain = 2 / 3 := by
  have h := fair.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off selected leftGain left_off
  rw [fair_mass, fair_left,
    ← FinDist.conditionalOn_eq_conditionalOnOrSelf fair selected fair_pos] at h
  linarith

theorem fair_selected_right :
    (fair.conditionalOn selected fair_pos).expect rightGain = 2 / 3 := by
  have h := fair.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off selected rightGain right_off
  rw [fair_mass, fair_right,
    ← FinDist.conditionalOn_eq_conditionalOnOrSelf fair selected fair_pos] at h
  linarith

/-- Exact negative covariance of two fair independent indicators once the
all-zero outcome is omitted. -/
theorem fair_selected_covariance :
    (fair.conditionalOn selected fair_pos).expect (fun x ↦ leftGain x * rightGain x) -
        (fair.conditionalOn selected fair_pos).expect leftGain *
          (fair.conditionalOn selected fair_pos).expect rightGain = -(1 / 9) := by
  rw [fair.covariance_conditionalOn_eq_of_baseline selected fair_pos
    leftGain rightGain 0 0 left_off right_off fair_uncorrelated]
  simp only [sub_zero]
  rw [fair_mass, fair_selected_left, fair_selected_right]
  norm_num

/-- A fair common shock: the two indicators are always equal, not independent. -/
noncomputable def commonShock : FinDist (Fin 2 × Fin 2) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩
    (FinDist.pure (0, 0)) (FinDist.pure (1, 1))

theorem common_mass : commonShock.probEvent selected = 1 / 2 := by
  rw [FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, selected]
  change commonShock.pmf (0, 1) + (commonShock.pmf (1, 0) + commonShock.pmf (1, 1)) = 1 / 2
  unfold commonShock
  simp only [FinDist.mixture_pmf, FinDist.pure_pmf]
  norm_num

theorem common_pos : 0 < commonShock.probEvent selected := by rw [common_mass]; norm_num

theorem common_left : commonShock.expect leftGain = 1 / 2 := by
  rw [commonShock, FinDist.expect_mixture]
  norm_num [FinDist.expect_pure, leftGain, smul_eq_mul]

theorem common_right : commonShock.expect rightGain = 1 / 2 := by
  rw [commonShock, FinDist.expect_mixture]
  norm_num [FinDist.expect_pure, rightGain, smul_eq_mul]

theorem common_product : commonShock.expect (fun x ↦ leftGain x * rightGain x) = 1 / 2 := by
  rw [commonShock, FinDist.expect_mixture]
  norm_num [FinDist.expect_pure, leftGain, rightGain, smul_eq_mul]

/-- Dropping the original covariance premise is invalid: the selected law
here has covariance zero, whereas the zero-covariance formula predicts minus one half. -/
theorem dependent_falsifier :
    let c := commonShock.conditionalOn selected common_pos
    c.expect (fun x ↦ leftGain x * rightGain x) - c.expect leftGain * c.expect rightGain = 0 ∧
      -((1 - commonShock.probEvent selected) * c.expect leftGain * c.expect rightGain) =
        -(1 / 2) := by
  dsimp only
  have hF := commonShock.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off
    selected leftGain left_off
  have hG := commonShock.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off
    selected rightGain right_off
  have hFG := commonShock.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off selected
    (fun x ↦ leftGain x * rightGain x) (fun x hx ↦ by rw [left_off x hx, zero_mul])
  rw [common_mass, common_left,
    ← FinDist.conditionalOn_eq_conditionalOnOrSelf commonShock selected common_pos] at hF
  rw [common_mass, common_right,
    ← FinDist.conditionalOn_eq_conditionalOnOrSelf commonShock selected common_pos] at hG
  rw [common_mass, common_product,
    ← FinDist.conditionalOn_eq_conditionalOnOrSelf commonShock selected common_pos] at hFG
  have f1 : (commonShock.conditionalOn selected common_pos).expect leftGain = 1 := by
    linarith
  have g1 : (commonShock.conditionalOn selected common_pos).expect rightGain = 1 := by
    linarith
  have fg1 : (commonShock.conditionalOn selected common_pos).expect
      (fun x ↦ leftGain x * rightGain x) = 1 := by
    linarith
  rw [f1, g1, fg1, common_mass]
  norm_num


/-- The selection event which keeps equal indicators. Removing the off-diagonal
rows does not remove only joint baseline rows. This has the same independent
prior as the fair example but raises, rather than lowers, covariance. -/
def diagonal : Set (Fin 2 × Fin 2) := {x | x.1 = x.2}

instance : DecidablePred (· ∈ diagonal) := fun x ↦
  inferInstanceAs (Decidable (x.1 = x.2))

theorem diagonal_mass : fair.probEvent diagonal = 1 / 2 := by
  rw [FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, fair, diagonal, FinDist.uniform_apply]

theorem diagonal_pos : 0 < fair.probEvent diagonal := by rw [diagonal_mass]; norm_num

theorem diagonal_falsifier :
    let c := fair.conditionalOn diagonal diagonal_pos
    c.expect (fun x ↦ leftGain x * rightGain x) - c.expect leftGain * c.expect rightGain =
      1 / 4 := by
  dsimp only
  have hF : (fair.conditionalOn diagonal diagonal_pos).expect leftGain = 1 / 2 := by
    rw [FinDist.expect_conditionalOn, Finset.sum_filter, Fintype.sum_prod_type, diagonal_mass]
    norm_num [Fin.sum_univ_two, fair, diagonal, leftGain, FinDist.uniform_apply, smul_eq_mul]
  have hG : (fair.conditionalOn diagonal diagonal_pos).expect rightGain = 1 / 2 := by
    rw [FinDist.expect_conditionalOn, Finset.sum_filter, Fintype.sum_prod_type, diagonal_mass]
    norm_num [Fin.sum_univ_two, fair, diagonal, rightGain, FinDist.uniform_apply, smul_eq_mul]
  have hFG : (fair.conditionalOn diagonal diagonal_pos).expect
      (fun x ↦ leftGain x * rightGain x) = 1 / 2 := by
    rw [FinDist.expect_conditionalOn, Finset.sum_filter, Fintype.sum_prod_type, diagonal_mass]
    norm_num [Fin.sum_univ_two, fair, diagonal, leftGain, rightGain, FinDist.uniform_apply,
      smul_eq_mul]
  rw [hF, hG, hFG]
  norm_num

end MathEconLibTest.SelectionBias
