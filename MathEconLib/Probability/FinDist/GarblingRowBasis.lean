/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Basis certificates for a common garbling

A spanning list of likelihood rows is enough to check stochastic garbling:
one verifies feasibility on the spanning rows and verifies that the target
likelihood rows satisfy the same linear combinations. This also establishes
the local subset test obtained by adding one row to the spanning list.
Coefficients may be signed. No linear independence premise is required.
-/

@[expose] public section
open BigOperators
namespace MathEconLib.Probability.FinDist
variable {Θ Y Z B : Type*} [Fintype Y] [Fintype Z] [Fintype B]

/-- The same linear relation between likelihood rows is preserved by every kernel. -/
lemma garbling_preserves_row_relation (P : Θ → FinDist Y) (b : B → Θ)
    (θ : Θ) (c : B → ℝ) (M : Y → FinDist Z)
    (h : ∀ y, (P θ).pmf y = ∑ i, c i * (P (b i)).pmf y) (z : Z) :
    (finMixture (P θ) M).pmf z =
      ∑ i, c i * (finMixture (P (b i)) M).pmf z := by
  simp only [finMixture_pmf, h]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A basis-row kernel extends exactly when target rows respect the same coefficients. -/
theorem common_garbling_iff_basis
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (b : B → Θ) (c : Θ → B → ℝ)
    (hP : ∀ θ y, (P θ).pmf y = ∑ i, c θ i * (P (b i)).pmf y) :
    (∃ M : Y → FinDist Z, ∀ θ, finMixture (P θ) M = Q θ) ↔
      (∃ M : Y → FinDist Z, ∀ i, finMixture (P (b i)) M = Q (b i)) ∧
      (∀ θ z, (Q θ).pmf z = ∑ i, c θ i * (Q (b i)).pmf z) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨⟨M, fun i ↦ hM (b i)⟩, ?_⟩
    intro θ z
    simpa only [hM] using garbling_preserves_row_relation P b θ (c θ) M (hP θ) z
  · rintro ⟨⟨M, hM⟩, hQ⟩
    refine ⟨M, fun θ ↦ FinDist.ext _ _ (fun z ↦ ?_)⟩
    rw [garbling_preserves_row_relation P b θ (c θ) M (hP θ) z]
    simpa only [hM] using (hQ θ z).symm

/-- Testing each spanning family extended by a single state suffices globally. -/
theorem common_garbling_of_basis_extensions [Nonempty Θ]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (b : B → Θ) (c : Θ → B → ℝ)
    (hP : ∀ θ y, (P θ).pmf y = ∑ i, c θ i * (P (b i)).pmf y)
    (h : ∀ θ, ∃ M : Y → FinDist Z,
      (∀ i, finMixture (P (b i)) M = Q (b i)) ∧ finMixture (P θ) M = Q θ) :
    ∃ M : Y → FinDist Z, ∀ θ, finMixture (P θ) M = Q θ := by
  apply (common_garbling_iff_basis P Q b c hP).2
  obtain ⟨M, hM, _⟩ := h (Classical.choice ‹Nonempty Θ›)
  refine ⟨⟨M, hM⟩, ?_⟩
  intro θ z
  obtain ⟨N, hN, hθ⟩ := h θ
  simpa only [hN, hθ] using garbling_preserves_row_relation P b θ (c θ) N (hP θ) z

end MathEconLib.Probability.FinDist
