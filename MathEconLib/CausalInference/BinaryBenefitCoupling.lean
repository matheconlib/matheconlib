/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Sharp binary individual-response bounds

For a binary outcome, fixed control and treatment marginals leave the probability
of individual benefit only partially identified. The full Fréchet interval is
attained by finite joint laws; harm, mean effect and second moment are then linked.
This is a two-regime population-law identification result, not an estimation theorem.
-/

@[expose] public section

open MathEconLib.Probability BigOperators

namespace MathEconLib.CausalInference.PotentialResponse

/-- The canonical response schedule on ordered pairs of binary outcomes. -/
def binaryPair : PotentialResponse Bool (Fin 2 × Fin 2) (Fin 2) :=
  fun b i ↦ if b then i.2 else i.1

private theorem sumPair (d : FinDist (Fin 2 × Fin 2)) :
    d.pmf (0, 0) + d.pmf (0, 1) + (d.pmf (1, 0) + d.pmf (1, 1)) = 1 := by
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_two] using d.sum_one

/-- Control success is the sum of the harmed and always-successful cells. -/
theorem control_success (d : FinDist (Fin 2 × Fin 2)) :
    (d.map (binaryPair false)).pmf 1 = d.pmf (1, 0) + d.pmf (1, 1) := by
  simp [binaryPair, FinDist.map_apply, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Treatment success is the sum of the helped and always-successful cells. -/
theorem treatment_success (d : FinDist (Fin 2 × Fin 2)) :
    (d.map (binaryPair true)).pmf 1 = d.pmf (0, 1) + d.pmf (1, 1) := by
  simp [binaryPair, FinDist.map_apply, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Every joint law satisfies both sharp lower and upper benefit bounds. -/
theorem benefit_bounds (d : FinDist (Fin 2 × Fin 2)) :
    let p := (d.map (binaryPair false)).pmf 1
    let q := (d.map (binaryPair true)).pmf 1
    max 0 (q - p) ≤ d.pmf (0, 1) ∧ d.pmf (0, 1) ≤ min q (1 - p) := by
  dsimp only
  rw [control_success, treatment_success, max_le_iff, le_min_iff]
  refine ⟨⟨d.nonneg _, ?_⟩, ?_, ?_⟩ <;>
    linarith [sumPair d, d.nonneg (0, 0), d.nonneg (1, 0), d.nonneg (1, 1)]

/-- Construct the unique joint table for a given admissible benefit mass. -/
noncomputable def binaryCoupling (p q t : ℝ)
    (hl : max 0 (q - p) ≤ t) (hu : t ≤ min q (1 - p)) :
    FinDist (Fin 2 × Fin 2) :=
  ⟨fun i ↦ if i.1 = 0 then (if i.2 = 0 then 1 - p - t else t)
      else (if i.2 = 0 then p - q + t else q - t),
    by
      intro i
      rcases i with ⟨a, b⟩
      have h1 := max_le_iff.mp hl
      have h2 := le_min_iff.mp hu
      fin_cases a <;> fin_cases b <;> simp <;> linarith,
    by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

/-- Every table in the interval has the specified beneficiary mass. -/
theorem binaryCoupling_benefit (p q t : ℝ)
    (hl : max 0 (q - p) ≤ t) (hu : t ≤ min q (1 - p)) :
    (binaryCoupling p q t hl hu).pmf (0, 1) = t := by
  rfl

/-- Every table in the interval preserves the control success mass. -/
theorem binaryCoupling_control (p q t : ℝ)
    (hl : max 0 (q - p) ≤ t) (hu : t ≤ min q (1 - p)) :
    ((binaryCoupling p q t hl hu).map (binaryPair false)).pmf 1 = p := by
  rw [control_success]
  change p - q + t + (q - t) = p
  ring

/-- Every table in the interval preserves the treatment success mass. -/
theorem binaryCoupling_treatment (p q t : ℝ)
    (hl : max 0 (q - p) ≤ t) (hu : t ≤ min q (1 - p)) :
    ((binaryCoupling p q t hl hu).map (binaryPair true)).pmf 1 = q := by
  rw [treatment_success]
  change t + (q - t) = q
  ring

private theorem binary_law_eq (a b : FinDist (Fin 2)) (h : a.pmf 1 = b.pmf 1) :
    a = b := by
  apply FinDist.ext
  intro i
  fin_cases i
  · change a.pmf 0 = b.pmf 0
    linarith [a.sum_pmf_two, b.sum_pmf_two]
  · exact h

/-- Full marginal laws, not only observed means, are preserved. Every real point
in the closed interval is attained by an explicit finite coupling. -/
theorem exists_benefit_iff (d0 d1 : FinDist (Fin 2)) (t : ℝ) :
    (∃ d : FinDist (Fin 2 × Fin 2), d.map (binaryPair false) = d0 ∧
      d.map (binaryPair true) = d1 ∧ d.pmf (0, 1) = t) ↔
    max 0 (d1.pmf 1 - d0.pmf 1) ≤ t ∧ t ≤ min (d1.pmf 1) (1 - d0.pmf 1) := by
  constructor
  · rintro ⟨d, h0, h1, rfl⟩
    simpa only [h0, h1] using benefit_bounds d
  · rintro ⟨hl, hu⟩
    exact ⟨binaryCoupling _ _ _ hl hu,
      binary_law_eq _ _ (binaryCoupling_control _ _ _ hl hu),
      binary_law_eq _ _ (binaryCoupling_treatment _ _ _ hl hu),
      binaryCoupling_benefit _ _ _ hl hu⟩

/-- Average effect identifies net benefit, not the share of beneficiaries. -/
theorem net_benefit (d : FinDist (Fin 2 × Fin 2)) :
    d.pmf (0, 1) - d.pmf (1, 0) =
      (d.map (binaryPair true)).pmf 1 - (d.map (binaryPair false)).pmf 1 := by
  rw [control_success, treatment_success]
  ring

/-- For binary numerical outcomes, squared individual effect equals the mass
of the two off-diagonal cells. -/
theorem effect_second_moment (d : FinDist (Fin 2 × Fin 2)) :
    d.expect (fun i ↦ ((i.2.val : ℝ) - i.1.val)^2) =
      d.pmf (0, 1) + d.pmf (1, 0) := by
  simp [FinDist.expect, Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_mul]

/-- The second moment is an affine function of the beneficiary share at fixed
marginals; hence opposite endpoint couplings also sharply bound it. -/
theorem effect_second_moment_eq (d : FinDist (Fin 2 × Fin 2)) :
    d.expect (fun i ↦ ((i.2.val : ℝ) - i.1.val)^2) =
      2 * d.pmf (0, 1) -
        ((d.map (binaryPair true)).pmf 1 - (d.map (binaryPair false)).pmf 1) := by
  rw [effect_second_moment]
  linarith [net_benefit d]

end MathEconLib.CausalInference.PotentialResponse

