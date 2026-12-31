/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ComparativeStatics.PosteriorTopkis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Fully revealing binary posterior example

A positive two-state prior is conditioned on either singleton signal event.
The actual posteriors are Dirac laws, hence ordered by stochastic dominance.
With increasing action gains the optimal action rises, but reversing the
state dependence reverses unique optimal actions despite the same beliefs.
-/

set_option linter.privateModule false

open MathEconLib MathEconLib.Probability MathEconLib.ComparativeStatics
open MathEconLib.Choice MeasureTheory

namespace MathEconLibTest.PosteriorTopkis

private noncomputable def prior : FinDist (Fin 2) :=
  ⟨![(1 : ℝ) / 2, 1 / 2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]⟩

private theorem prior_mass (i : Fin 2) : prior.pmf i = 1 / 2 := by
  fin_cases i <;> rfl

private theorem event_mass (t : Fin 2) : prior.probEvent {t} = 1 / 2 := by
  rw [FinDist.probEvent_eq_sum_ite]
  simp only [← FinDist.pmf_eq_coe, prior_mass, Set.mem_singleton_iff]
  fin_cases t <;> norm_num [Fin.sum_univ_two]

private theorem event_pos (t : Fin 2) : 0 < prior.probEvent {t} := by
  rw [event_mass]
  norm_num

private noncomputable def post (t : Fin 2) : FinDist (Fin 2) :=
  prior.conditionalOn {t} (event_pos t)

/-- Conditioning the actual positive prior on either revelation gives the
corresponding sure state. -/
theorem posterior_eq_pure (t : Fin 2) : post t = FinDist.pure t := by
  apply FinDist.ext
  intro j
  rw [FinDist.pmf_eq_coe, post, FinDist.conditionalOn_apply, FinDist.pure_pmf]
  by_cases h : j = t
  · subst j
    norm_num [FinDist.condProb, event_mass, ← FinDist.pmf_eq_coe, prior_mass]
  · have h' : t ≠ j := Ne.symm h
    simp [FinDist.condProb, event_mass, h, h']

private theorem ordered_post (s t : Fin 2) (h : s ≤ t) :
    StochasticLE (post s).toMeasure (post t).toMeasure := by
  rw [posterior_eq_pure, posterior_eq_pure]
  exact FinDist.stochasticLE_toMeasure_pure_iff.mpr h

private def gains (a θ : Fin 2) : ℝ := if a = 1 then 2 * ((θ : ℕ) : ℝ) - 1 else 0
private def reversed (a θ : Fin 2) : ℝ := if a = 1 then 1 - 2 * ((θ : ℕ) : ℝ) else 0

private theorem supermod (θ a b : Fin 2) :
    gains a θ + gains b θ ≤ gains (a ⊔ b) θ + gains (a ⊓ b) θ := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

private theorem incDiff (a b : Fin 2) (hab : a ≤ b) :
    Monotone (fun θ => gains b θ - gains a θ) := by
  intro s t hst
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    norm_num [gains] at *

/-- Actual posterior choice sets rise under increasing differences. -/
theorem posterior_choice_rises :
    StrongSetLE
      (ChoiceFunction.ofValue (fun a => (post 0).expect (gains a)) Set.univ)
      (ChoiceFunction.ofValue (fun a => (post 1).expect (gains a)) Set.univ) := by
  apply strongSetLE_posterior_of_supermodular gains post ordered_post supermod incDiff
    (by decide : (0 : Fin 2) ≤ 1)
  intro a _ b _
  simp

/-- The posteriors remain genuinely FOSD ordered but reversed differences
force a strictly downward choice, falsifying a dominance-only conclusion. -/
theorem dominance_alone_fails :
    StochasticLE (post 0).toMeasure (post 1).toMeasure ∧
    ¬ StrongSetLE
      (ChoiceFunction.ofValue (fun a => (post 0).expect (reversed a)) Set.univ)
      (ChoiceFunction.ofValue (fun a => (post 1).expect (reversed a)) Set.univ) := by
  refine ⟨ordered_post 0 1 (by decide), ?_⟩
  intro h
  have hhi : (1 : Fin 2) ∈
      ChoiceFunction.ofValue (fun a => (post 0).expect (reversed a)) Set.univ := by
    rw [ChoiceFunction.mem_ofValue]
    refine ⟨Set.mem_univ _, ?_⟩
    intro a _
    fin_cases a <;> norm_num [posterior_eq_pure, FinDist.expect_pure, reversed]
  have hlo : (0 : Fin 2) ∈
      ChoiceFunction.ofValue (fun a => (post 1).expect (reversed a)) Set.univ := by
    rw [ChoiceFunction.mem_ofValue]
    refine ⟨Set.mem_univ _, ?_⟩
    intro a _
    fin_cases a <;> norm_num [posterior_eq_pure, FinDist.expect_pure, reversed]
  have hb := (h hhi hlo).1
  rw [inf_eq_right.mpr (by decide : (0 : Fin 2) ≤ 1), ChoiceFunction.mem_ofValue] at hb
  have hh := hb.2 (show (1 : Fin 2) ∈ Set.univ from Set.mem_univ _)
  norm_num [posterior_eq_pure, FinDist.expect_pure, reversed] at hh

end MathEconLibTest.PosteriorTopkis

#print axioms MathEconLib.ComparativeStatics.posterior_expect_supermodular
#print axioms MathEconLib.ComparativeStatics.posterior_expect_increasingDifferences
#print axioms MathEconLib.ComparativeStatics.monotone_gain_iff_all_stochasticLE
#print axioms MathEconLib.ComparativeStatics.strongSetLE_posterior_of_supermodular
#print axioms MathEconLib.ComparativeStatics.greatest_posterior_optimal_le
#print axioms MathEconLib.ComparativeStatics.least_posterior_optimal_le
#print axioms MathEconLibTest.PosteriorTopkis.posterior_eq_pure
#print axioms MathEconLibTest.PosteriorTopkis.posterior_choice_rises
#print axioms MathEconLibTest.PosteriorTopkis.dominance_alone_fails
