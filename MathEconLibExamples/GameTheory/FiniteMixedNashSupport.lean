/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite

/-!
# Supported pure best responses in a finite mixed Nash equilibrium

In this two-player game, the row player's payoffs are `(2, 0)`, `(0, 2)`, and `(0, 0)`.
The column player's payoff is always zero. Against equal probabilities on the two columns,
the three rows yield expected payoffs `1, 1, 0`. The support criterion certifies an equal mix
of the first two rows and rules out positive probability on the third row.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.FiniteMixedNashSupport

/-- Player `0` picks one of three rows, and player `1` picks one of two columns. -/
abbrev Action (i : Fin 2) : Type := Fin (if i = 0 then 3 else 2)

/-- The row player earns two in the first two diagonal cells and zero elsewhere.
The column player's payoff is always zero. -/
def game : StrategicGame (Fin 2) Action ℝ where
  payoff i s := if i = 0 then ![![2, 0], ![0, 2], ![0, 0]] (s 0) (s 1) else 0

/-- The row law `d` together with the uniform column law. -/
def profile (d : FinDist (Fin 3)) : StrategicGame.FiniteMixedStrategy Action :=
  (piFinTwoEquiv (fun i ↦ FinDist (Action i))).symm (d, (FinDist.uniform : FinDist (Fin 2)))

/-- Equal probabilities on the first two rows. -/
def equalFirstTwo : FinDist (Fin 3) :=
  FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

/-- Against uniform columns, the first two rows each earn one and the third earns zero. -/
lemma rowDeviation_payoff (d : FinDist (Fin 3)) (a : Fin 3) :
    game.finiteExpectedPayoff 0 (Function.update (profile d) 0 (FinDist.pure a)) =
      ![1, 1, 0] a := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum, ← (piFinTwoEquiv Action).symm.sum_comp,
    Fintype.sum_prod_type]
  change (∑ x : Fin 3, ∑ y : Fin 2, (_ : ℝ)) = _
  fin_cases a <;>
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_two, game, profile,
      piFinTwoEquiv, FinDist.uniform_apply]

/-- The equal mix of the first two rows is a Nash equilibrium against uniform columns. -/
theorem equalFirstTwo_isFiniteMixedNash : game.IsFiniteMixedNash (profile equalFirstTwo) := by
  apply (game.isFiniteMixedNash_iff_support_max _).2
  rw [Fin.forall_fin_two]
  constructor
  · intro a ha b
    change 0 < equalFirstTwo.pmf a at ha
    simp only [rowDeviation_payoff]
    fin_cases a <;> fin_cases b <;>
      norm_num [equalFirstTwo, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf] at *
  · intro a _ b
    simp [StrategicGame.finiteExpectedPayoff_eq_sum, game]

/-- A row law assigning positive mass to the third row cannot be part of a Nash equilibrium
against uniform columns. -/
theorem not_isFiniteMixedNash_of_third_row_pos (d : FinDist (Fin 3)) (hd : 0 < d.pmf 2) :
    ¬ game.IsFiniteMixedNash (profile d) := by
  intro h
  have hle := (game.isFiniteMixedNash_iff_support_max _).1 h 0 (2 : Fin 3) hd (0 : Fin 3)
  simp only [rowDeviation_payoff] at hle
  norm_num at hle

/-- Uniform probabilities on all three rows give positive mass to a suboptimal action. -/
example : ¬ game.IsFiniteMixedNash (profile FinDist.uniform) :=
  not_isFiniteMixedNash_of_third_row_pos _ (by norm_num [FinDist.uniform_pmf])

end MathEconLibExamples.GameTheory.FiniteMixedNashSupport
