/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism.FullSurplusExtraction
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum

/-!
# Full surplus extraction with two correlated bidders

Two bidders, indexed by `Bool`, each have a binary type. Under the prior, the bidders' types agree
with probability two thirds, so each bidder's conditional belief puts weight two thirds on the
opponent sharing its type. The two conditional beliefs differ, so the prior is convexly
independent. The object's value to a bidder depends on both types. Crémer and McLean's theorem
then gives an efficient, Bayesian incentive compatible mechanism that leaves every type zero
interim utility and collects the expected highest value as revenue.

A product prior on the same types is not convexly independent: every type has the same
conditional belief, so the theorem says nothing there.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096).
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLib.Examples.Mechanism.FullSurplusExtraction

/-- Each bidder has a binary type. -/
abbrev Θ : Bool → Type := fun _ ↦ Bool

/-- Profiles with agreeing types have mass one third each; disagreeing profiles one sixth. -/
def priorMass (θ : Profile Θ) : ℝ := if θ true = θ false then 1 / 3 else 1 / 6

/-- The correlated prior on the four type profiles. -/
def prior : FinDist (Profile Θ) :=
  ⟨priorMass, fun θ ↦ by unfold priorMass; split_ifs <;> norm_num, by
    rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [priorMass, Equiv.boolArrowEquivProd]
    norm_num⟩

/-- Inserting a type into a constant opponent profile. -/
lemma insert_const_apply (i s b j : Bool) :
    insert (Θ := Θ) i s (fun _ ↦ b) j = if j = i then s else b := by
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Two own types with the same conditional belief satisfy the cross-product identity for the
prior masses. -/
lemma cross_eq_of_condBelief_eq {d : FinDist (Profile Θ)} {i s t : Bool}
    (h : condBelief d i s = condBelief d i t) (θo θo' : OpponentProfile Θ i) :
    d (insert i s θo) * d (insert i t θo') = d (insert i s θo') * d (insert i t θo) := by
  rw [← marginalD_mul_condBelief d i s θo, ← marginalD_mul_condBelief d i t θo',
    ← marginalD_mul_condBelief d i s θo', ← marginalD_mul_condBelief d i t θo, h]
  ring

/-- With binary types, a prior is convexly independent once each type's conditional belief differs
from the other type's, which a failure of the cross-product identity witnesses. -/
lemma isConvexlyIndependent_of_cross {d : FinDist (Profile Θ)}
    (h : ∀ i s : Bool, ∃ θo θo' : OpponentProfile Θ i,
      d (insert i s θo) * d (insert i (!s) θo') ≠ d (insert i s θo') * d (insert i (!s) θo)) :
    IsConvexlyIndependent d := by
  intro i s hmix
  rw [FiniteMixture.isMixture_iff_exists_expect_eq] at hmix
  obtain ⟨μ, hμ⟩ := hmix
  have hconst : (fun t : {t : Bool // t ≠ s} ↦ (condBelief d i t).pmf) =
      fun _ ↦ (condBelief d i (!s)).pmf := by
    funext t
    obtain ⟨t, ht⟩ := t
    cases s <;> cases t <;> simp_all
  rw [hconst, FinDist.expect_const] at hμ
  obtain ⟨θo, θo', hne⟩ := h i s
  exact hne (cross_eq_of_condBelief_eq (Subtype.ext hμ).symm θo θo')

/-- The correlated prior is convexly independent. -/
theorem prior_isConvexlyIndependent : IsConvexlyIndependent prior := by
  refine isConvexlyIndependent_of_cross fun i s ↦ ⟨fun _ ↦ s, fun _ ↦ !s, ?_⟩
  change priorMass _ * priorMass _ ≠ priorMass _ * priorMass _
  simp only [priorMass, insert_const_apply]
  cases i <;> cases s <;> norm_num

/-- Each bidder values the object at two, plus one for its own high type and one half for the
other bidder's high type. -/
def value (i : Bool) (θ : Profile Θ) : ℝ :=
  2 + (if θ i then 1 else 0) + (if θ (!i) then 1 / 2 else 0)

/-- Values depend on the other bidder's type. -/
example : value true (fun _ ↦ true) ≠ value true (fun j ↦ j) := by
  norm_num [value]

/-- Crémer–McLean for the correlated two-bidder example: an efficient, Bayesian incentive
compatible mechanism leaves every type zero interim utility and has expected revenue equal to the
expected highest value. -/
theorem exists_fullSurplusExtraction_example :
    ∃ M : DirectMechanism Bool Θ Bool,
      (∀ θ j, value j θ ≤ value (M.outcome θ) θ) ∧
      IsBIC (QuasilinearEnvironment.singleObject value) M prior.toMeasure
        (finDistBeliefs prior) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.singleObject value) M prior.toMeasure
        (finDistBeliefs prior) i s s = 0) ∧
      prior.expect M.revenue = prior.expect (fun θ ↦ value (M.outcome θ) θ) :=
  exists_fullSurplusExtraction_singleObject value prior_isConvexlyIndependent

/-- Under independent uniform types every type has the same conditional belief, so the product
prior is not convexly independent. -/
theorem not_isConvexlyIndependent_uniform :
    ¬ IsConvexlyIndependent (FinDist.productD fun _ : Bool ↦ (FinDist.uniform : FinDist Bool)) :=
  not_isConvexlyIndependent_productD _ (i := true) (s := true) (t := false) (by decide)

end MathEconLib.Examples.Mechanism.FullSurplusExtraction
