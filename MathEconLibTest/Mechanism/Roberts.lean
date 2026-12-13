/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.AffineMaximizer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Roberts' theorem: dictatorship and the boundary controls

* Roberts' theorem recovers dictatorship as an affine maximizer from its DSIC property.
* **Two outcomes.** With two agents and outcomes `0` and `1`, select `0` exactly when both agents
  weakly prefer it. The rule is onto and DSIC without transfers, but it is not an affine
  maximizer. So Roberts' theorem needs at least three outcomes.
* **Not onto.** The same rule with a third outcome `2` that it never selects is DSIC without
  transfers, but not an affine maximizer: raising every agent's value for `2` makes `2` the strict
  weighted-welfare maximizer. So Roberts' theorem needs ontoness.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.Roberts

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Examples.Mechanism.AffineMaximizer

section Dictatorship

theorem dictator_surjective : Function.Surjective (dictator (I := Fin 2) (A := Fin 3) 0) := by
  intro x
  refine ⟨fun _ d ↦ if d = x then 1 else 0, ?_⟩
  have h := isMaxOn_univ_iff.1 (isMaxOn_dictator (0 : Fin 2) fun _ d ↦ if d = x then 1 else 0) x
  generalize dictator 0 (fun _ d ↦ if d = x then 1 else 0) = a at h
  by_contra hne
  simp [hne] at h
  linarith

/-- Roberts' theorem recovers dictatorship as an affine maximizer from its DSIC property. -/
example : IsAffineMaximizer (dictator (I := Fin 2) (A := Fin 3) 0) :=
  isAffineMaximizer_of_isDSIC (by simp) dictator_surjective (isDSIC_dictatorship 0)

end Dictatorship

section Unanimity

variable {n : ℕ}

/-- Select `0` exactly when both agents weakly prefer `0` to `1`; otherwise select `1`. -/
noncomputable def unanimity (v : Fin 2 → Fin (n + 2) → ℝ) : Fin (n + 2) :=
  if v 0 1 ≤ v 0 0 ∧ v 1 1 ≤ v 1 0 then 0 else 1

/-- The unanimity rule without transfers. -/
noncomputable def unanimityMechanism : DirectMechanism (Fin 2) (fun _ ↦ Fin (n + 2) → ℝ)
    (Fin (n + 2)) :=
  ⟨unanimity, fun _ _ ↦ 0⟩

/-- The unanimity rule is DSIC without transfers: an agent who prefers `1` can only lose by
supporting `0`, and an agent who weakly prefers `0` gets it whenever the other agent agrees. -/
theorem isDSIC_unanimityMechanism :
    IsDSIC (.ofPrivate fun _ t a ↦ t a) (unanimityMechanism (n := n)) := by
  intro i θ r
  simp only [QuasilinearEnvironment.utility_eq_value_add_transfer,
    QuasilinearEnvironment.value_ofPrivate, unanimityMechanism, unanimity, add_zero]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] <;> split_ifs <;> simp_all <;> linarith

/-- Agent `0`'s and agent `1`'s difference between outcomes `0` and `1`. -/
def diffProfile (d₀ d₁ : ℝ) : Fin 2 → Fin (n + 2) → ℝ :=
  fun i a ↦ if a = 0 then (if i = 0 then d₀ else d₁) else 0

theorem unanimity_diffProfile {d₀ d₁ : ℝ} (h : d₀ < 0 ∨ d₁ < 0) :
    unanimity (diffProfile (n := n) d₀ d₁) = 1 := by
  unfold unanimity
  split_ifs with hc
  · exfalso
    obtain ⟨h0, h1⟩ := hc
    simp [diffProfile] at h0 h1
    rcases h with h | h <;> linarith
  · rfl

/-- At a profile where `1` is selected, weighted welfare cannot prefer `0`. -/
private theorem weighted_le {k : Fin 2 → ℝ} {C : Fin (n + 2) → ℝ}
    (hmax : ∀ v, IsMaxOn (affineWelfare k C v) Set.univ (unanimity v)) {d₀ d₁ : ℝ}
    (h : d₀ < 0 ∨ d₁ < 0) : k 0 * d₀ + k 1 * d₁ + C 0 ≤ C 1 := by
  have := isMaxOn_univ_iff.1 (hmax (diffProfile d₀ d₁)) 0
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  rw [unanimity_diffProfile h] at this
  simpa [affineWelfare, diffProfile, Fin.sum_univ_two, h10] using this

/-- No weights, nonnegative and not all zero, make the unanimity rule an affine maximizer: if
agent `1` had positive weight, a large difference for agent `1` with agent `0` against `0` would
make `0` strictly better, and symmetrically for agent `0`. -/
theorem not_isAffineMaximizer_unanimity : ¬ IsAffineMaximizer (unanimity (n := n)) := by
  rintro ⟨k, C, hk, hk0, hmax⟩
  have hk1 : k 1 = 0 := by
    by_contra hne
    have hpos : 0 < k 1 := lt_of_le_of_ne (hk 1) (Ne.symm hne)
    have := weighted_le hmax (d₀ := -1) (d₁ := (k 0 + C 1 - C 0 + 1) / k 1) (Or.inl (by norm_num))
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have hk0' : k 0 = 0 := by
    by_contra hne
    have hpos : 0 < k 0 := lt_of_le_of_ne (hk 0) (Ne.symm hne)
    have := weighted_le hmax (d₀ := (k 1 + C 1 - C 0 + 1) / k 0) (d₁ := -1) (Or.inr (by norm_num))
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  exact hk0 (funext fun i ↦ by fin_cases i <;> simp [hk0', hk1])

/-- **Two outcomes.** The unanimity rule on two outcomes is onto and DSIC without transfers, but
not an affine maximizer. -/
theorem twoOutcomes :
    Function.Surjective (unanimity (n := 0)) ∧
      IsDSIC (.ofPrivate fun _ t a ↦ t a) (unanimityMechanism (n := 0)) ∧
      ¬ IsAffineMaximizer (unanimity (n := 0)) := by
  refine ⟨fun x ↦ ?_, isDSIC_unanimityMechanism, not_isAffineMaximizer_unanimity⟩
  fin_cases x
  · exact ⟨0, by simp [unanimity]⟩
  · exact ⟨diffProfile (-1) (-1), unanimity_diffProfile (Or.inl (by norm_num))⟩

/-- **Not onto.** With a third outcome that is never selected, the unanimity rule is still DSIC
without transfers, but not an affine maximizer. -/
theorem notOnto :
    ¬ Function.Surjective (unanimity (n := 1)) ∧
      IsDSIC (.ofPrivate fun _ t a ↦ t a) (unanimityMechanism (n := 1)) ∧
      ¬ IsAffineMaximizer (unanimity (n := 1)) := by
  refine ⟨fun h ↦ ?_, isDSIC_unanimityMechanism, not_isAffineMaximizer_unanimity⟩
  obtain ⟨v, hv⟩ := h 2
  simp only [unanimity] at hv
  split_ifs at hv <;> simp at hv

/-- Three outcomes meet the cardinality hypothesis, so the rule above fails only ontoness. -/
example : 2 < Nat.card (Fin 3) := by simp

end Unanimity

end MathEconLib.Tests.Mechanism.Roberts

end
