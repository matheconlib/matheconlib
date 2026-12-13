/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.AffineMaximizer
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Dictatorship and a weighted VCG rule as affine maximizers

Two affine maximizers on the unrestricted quasilinear domain.

A dictatorship selects a favorite outcome of a fixed agent `d`. It maximizes the weighted welfare
with the unit vector at `d` as weights and no outcome constants. The weights of the other agents
vanish, so the weighted Groves converse does not apply, but no transfers are needed: the dictator
already gets a favorite outcome and no other report affects the selection.

A weighted VCG rule for two agents and three outcomes gives agent `1` twice agent `0`'s weight
and favors the outcomes by the constants `0`, `1` and `2`. Weighted Groves transfers with zero
offsets implement it. At the all-zero report profile the constants decide the outcome, and each
agent receives the constant of the selected outcome divided by its own weight.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.AffineMaximizer

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

section Dictatorship

variable {I A : Type*} [Finite A] [Nonempty A]

/-- A favorite outcome of the valuation `u`. -/
noncomputable def favorite (u : A → ℝ) : A :=
  (Finite.exists_max u).choose

theorem isMaxOn_favorite (u : A → ℝ) : IsMaxOn u Set.univ (favorite u) :=
  isMaxOn_univ_iff.2 fun a ↦ (Finite.exists_max u).choose_spec a

/-- Select a favorite outcome of agent `d`. -/
noncomputable def dictator (d : I) (v : I → A → ℝ) : A :=
  favorite (v d)

/-- The dictator's reported valuation is maximized at the selection. -/
theorem isMaxOn_dictator (d : I) (v : I → A → ℝ) : IsMaxOn (v d) Set.univ (dictator d v) :=
  isMaxOn_favorite (v d)

omit [Finite A] [Nonempty A] in
/-- With the unit vector at `d` as weights and no constants, weighted welfare is `d`'s value. -/
theorem affineWelfare_single [Fintype I] [DecidableEq I] (d : I) (v : I → A → ℝ) :
    affineWelfare (Pi.single d 1) 0 v = v d := by
  funext a
  simp [affineWelfare, Pi.single_apply]

/-- **Dictatorship is an affine maximizer** with the unit vector at the dictator as weights. -/
theorem isAffineMaximizer_dictator [Fintype I] (d : I) :
    IsAffineMaximizer (dictator (A := A) d) := by
  classical
  exact ⟨Pi.single d 1, 0, Pi.single_nonneg.2 zero_le_one, by simp, fun v ↦ by
    simpa only [affineWelfare_single] using isMaxOn_dictator d v⟩

/-- Dictatorship with no transfers. -/
noncomputable def dictatorship (d : I) : DirectMechanism I (fun _ ↦ A → ℝ) A :=
  ⟨dictator d, fun _ _ ↦ 0⟩

/-- **Dictatorship is DSIC without transfers**, although only the dictator has positive weight:
the dictator gets a favorite outcome and the other agents' reports do not affect the selection. -/
theorem isDSIC_dictatorship [DecidableEq I] (d : I) :
    IsDSIC (.ofPrivate fun _ t a ↦ t a) (dictatorship (A := A) d) := by
  intro i θ r
  simp only [QuasilinearEnvironment.utility_eq_value_add_transfer,
    QuasilinearEnvironment.value_ofPrivate, dictatorship, add_zero]
  by_cases hi : i = d
  · subst hi
    have := isMaxOn_dictator i (Function.update r i (θ i))
    rw [Function.update_self] at this
    exact isMaxOn_univ_iff.1 this _
  · have hd : Function.update r i (θ i) d = r d := Function.update_of_ne (Ne.symm hi) _ _
    rw [dictator, dictator, hd]

end Dictatorship

section WeightedVCG

/-- Agent `1` has twice agent `0`'s weight. -/
def weights : Fin 2 → ℝ := ![1, 2]

/-- Outcome `c` carries the constant `c`. -/
def constants : Fin 3 → ℝ := ![0, 1, 2]

/-- Select a maximizer of the weighted welfare. -/
noncomputable def weightedRule (v : Fin 2 → Fin 3 → ℝ) : Fin 3 :=
  (Finite.exists_max (affineWelfare weights constants v)).choose

theorem isMaxOn_weightedRule (v : Fin 2 → Fin 3 → ℝ) :
    IsMaxOn (affineWelfare weights constants v) Set.univ (weightedRule v) :=
  isMaxOn_univ_iff.2 fun a ↦ (Finite.exists_max (affineWelfare weights constants v)).choose_spec a

/-- The weighted VCG rule is an affine maximizer. -/
theorem isAffineMaximizer_weightedRule : IsAffineMaximizer weightedRule := by
  refine ⟨weights, constants, fun i ↦ ?_, fun h ↦ ?_, isMaxOn_weightedRule⟩
  · fin_cases i <;> norm_num [weights]
  · have := congrFun h 0
    norm_num [weights] at this

/-- The weighted VCG rule with weighted Groves transfers and zero offsets. -/
noncomputable def weightedVCG : DirectMechanism (Fin 2) (fun _ ↦ Fin 3 → ℝ) (Fin 3) :=
  affineGroves weightedRule weights constants fun _ _ ↦ 0

/-- **Weighted Groves transfers implement the weighted VCG rule.** -/
theorem isDSIC_weightedVCG : IsDSIC (.ofPrivate fun _ t a ↦ t a) weightedVCG :=
  isDSIC_affineGroves (fun i ↦ by fin_cases i <;> norm_num [weights]) isMaxOn_weightedRule
    fun _ _ _ ↦ rfl

/-- At the all-zero report profile only the constants matter, so outcome `2` is selected. -/
theorem weightedRule_zero : weightedRule 0 = 2 := by
  have h := isMaxOn_univ_iff.1 (isMaxOn_weightedRule 0) 2
  generalize weightedRule 0 = a at h
  fin_cases a <;> first | rfl | norm_num [affineWelfare, constants] at h

/-- At the all-zero report profile each agent receives the constant of the selected outcome
divided by its own weight. -/
theorem transfer_weightedVCG_zero :
    weightedVCG.transfer 0 0 = 2 ∧ weightedVCG.transfer 1 0 = 1 := by
  simp only [weightedVCG, transfer_affineGroves, weightedRule_zero]
  norm_num [weights, constants, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

end WeightedVCG

end MathEconLib.Examples.Mechanism.AffineMaximizer

end
