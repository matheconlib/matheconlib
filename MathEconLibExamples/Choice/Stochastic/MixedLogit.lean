/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit
public import MathEconLib.Probability.FinDist.Measure

/-!
# Recovering utility in a two-type mixed-logit model

Two equally likely taste types choose between an outside option (`false`) and a product (`true`).
The outside option has zero common utility and zero taste shift. The product has common utility
`log 2`; its taste shift is zero for type `false` and `log 3` for type `true`. The resulting product
choice probabilities are `2/3` and `6/7`, so its aggregate share is `16/21` and the outside share
is `5/21`.

The example constructs these strictly positive shares as a finite distribution, checks the
candidate utilities, and applies `MixedLogit.existsUnique_utility`. Every utility vector producing
these shares and normalized to zero at the outside option assigns `log 2` to the product.
-/

@[expose] public section

namespace MathEconLibExamples.Choice.Stochastic.MixedLogit

open MeasureTheory
open MathEconLib.Probability
open MathEconLib.Choice.Stochastic.MixedLogit
open scoped BigOperators

/-- The two taste types have equal probability. -/
noncomputable def tasteDistribution : FinDist Bool := FinDist.uniform

/-- Only type `true` receives the product-specific taste shift `log 3`. -/
noncomputable def tastes (t j : Bool) : ℝ := if j && t then Real.log 3 else 0

/-- The proposed common utilities, normalized at the outside option. -/
noncomputable def commonUtility (j : Bool) : ℝ := if j then Real.log 2 else 0

/-- Aggregate shares: `5/21` for the outside option and `16/21` for the product. -/
noncomputable def observedShares : FinDist Bool :=
  ⟨fun j ↦ if j then 16 / 21 else 5 / 21,
    (by intro j; cases j <;> norm_num), by norm_num [Fintype.sum_bool]⟩

/-- Both alternatives have strictly positive observed shares. -/
lemma observedShares_pos (j : Bool) : 0 < observedShares.pmf j := by
  change 0 < (if j then (16 : ℝ) / 21 else 5 / 21)
  cases j <;> norm_num

/-- The type without an additional product taste chooses the product with probability `2/3`. -/
lemma conditionalShare_false_true :
    conditionalShare tastes commonUtility false true = 2 / 3 := by
  norm_num [conditionalShare, tastes, commonUtility, Fintype.sum_bool,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The type with taste shift `log 3` chooses the product with probability `6/7`. -/
lemma conditionalShare_true_true :
    conditionalShare tastes commonUtility true true = 6 / 7 := by
  norm_num [conditionalShare, tastes, commonUtility, Fintype.sum_bool,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- Averaging the two conditional choice probabilities gives the specified distribution. -/
lemma share_commonUtility :
    share tasteDistribution.toMeasure tastes commonUtility = observedShares.pmf := by
  funext j
  change share tasteDistribution.toMeasure tastes commonUtility j =
    (if j then (16 : ℝ) / 21 else 5 / 21)
  rw [share, ← FinDist.expect_eq_integral]
  cases j <;> norm_num [FinDist.expect, tasteDistribution, FinDist.uniform_apply,
    conditionalShare, tastes, commonUtility, Fintype.sum_bool,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- The aggregate product share is `16/21`. -/
lemma share_commonUtility_true :
    share tasteDistribution.toMeasure tastes commonUtility true = 16 / 21 :=
  congrFun share_commonUtility true

/-- The aggregate outside share is `5/21`. -/
lemma share_commonUtility_false :
    share tasteDistribution.toMeasure tastes commonUtility false = 5 / 21 :=
  congrFun share_commonUtility false

/-- Taste shifts are measurable on the finite type space. -/
lemma tastes_aemeasurable (j : Bool) :
    AEMeasurable (fun t ↦ tastes t j) tasteDistribution.toMeasure :=
  (measurable_of_finite _).aemeasurable

/-- The proposed common utilities supply an explicit normalized inverse. -/
theorem exists_normalized_utility :
    ∃ u : Bool → ℝ, u false = 0 ∧
      share tasteDistribution.toMeasure tastes u = observedShares.pmf :=
  ⟨commonUtility, rfl, share_commonUtility⟩

/-- The main mixed-logit theorem gives a unique normalized inverse for these shares. -/
theorem existsUnique_normalized_utility :
    ∃! u : Bool → ℝ, u false = 0 ∧
      share tasteDistribution.toMeasure tastes u = observedShares.pmf :=
  existsUnique_utility tasteDistribution.toMeasure tastes tastes_aemeasurable false
    observedShares observedShares_pos

/-- Every normalized solution coincides with the explicitly calculated utility vector. -/
theorem normalized_solution_eq (u : Bool → ℝ) (hu : u false = 0)
    (hs : share tasteDistribution.toMeasure tastes u = observedShares.pmf) :
    u = commonUtility := by
  obtain ⟨w, _, hw⟩ := existsUnique_normalized_utility
  exact (hw u ⟨hu, hs⟩).trans (hw commonUtility ⟨rfl, share_commonUtility⟩).symm

/-- Every normalized solution recovers common product utility `log 2`. -/
theorem normalized_solution_true (u : Bool → ℝ) (hu : u false = 0)
    (hs : share tasteDistribution.toMeasure tastes u = observedShares.pmf) :
    u true = Real.log 2 := by
  rw [normalized_solution_eq u hu hs]
  rfl

end MathEconLibExamples.Choice.Stochastic.MixedLogit
