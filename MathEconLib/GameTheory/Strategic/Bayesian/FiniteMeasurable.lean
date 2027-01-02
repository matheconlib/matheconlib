/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Finite
public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.PureBNE
public import MathEconLib.Probability.FinDist.Measure

/-!
# Finite and measurable Bayesian payoffs

On finite discrete type spaces every strategy is measurable and every payoff in a complete real
normed space is integrable. Finite conditional payoff sums and measurable ex-ante payoffs therefore
describe the same incentives, including at zero-probability types.

## Main definitions

* `BayesianGame.toMeasurableStrategy`: Measurable strategies from finite type-contingent actions.
* `BayesianGame.exAntePayoffFin`: Expected payoff under a finite common prior.

## Main statements

* `BayesianGame.exAntePayoffFin_eq_exAntePayoff`: Agreement between finite expectation and integral.
* `BayesianGame.isBNEFin_iff_isBNE`: Equivalence of finite and measurable Bayesian equilibria.

## Tags

bayesian game, finite types, measurable strategy, expectation, equilibrium
-/

@[expose] public noncomputable section

open Function BigOperators MeasureTheory MathEconLib.Probability

namespace MathEconLib.GameTheory.BayesianGame

variable {I : Type*} {Θ : I → Type*} {A : I → Type*} {V : Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
    (G : BayesianGame I Θ A V) (d : FinDist (∀ i, Θ i))

section Finite

variable [AddCommMonoid V] [Module ℝ V]

/-- Ex-ante payoff as a finite probability-weighted sum over type profiles. -/
def exAntePayoffFin (i : I) (s : G.PureStrategy) : V :=
  d.expect (fun θ => G.payoff i (G.actionProfile s θ) θ)

/-- Ex-ante payoff after a strategy deviation averages the corresponding interim action payoffs. -/
lemma exAntePayoffFin_update (i : I) (s : G.PureStrategy) (f : Θ i → A i) :
    G.exAntePayoffFin d i (update s i f) =
      ∑ t, d.marginalD i t • G.interimPayoffActionFin d i t (f t) s := by
  -- Each own-type fiber contributes its marginal-weighted conditional payoff. On a positive fiber
  -- the deviation payoff agrees with the updated profile's payoff; a null fiber contributes zero.
  have hfiber : ∀ t, d.marginalD i t • G.interimPayoffActionFin d i t (f t) s =
      d.marginalD i t • (d.conditionalOnOrSelf {θ | θ i = t}).expect
        (fun θ => G.payoff i (G.actionProfile (update s i f) θ) θ) := by
    intro t
    by_cases hpos : 0 < d.marginalD i t
    · rw [G.interimPayoffActionFin_eq_expect_conditionalOn d i t (f t) s hpos,
        ← d.conditionalOn_eq_conditionalOnOrSelf _ (by rwa [FinDist.probEvent_coordFiber])]
      congr 1
      refine FinDist.expect_conditionalOn_congr _ _ _ fun θ (hθ : θ i = t) => ?_
      subst hθ
      congr 1
      funext j
      exact (Function.apply_update (fun k (g : Θ k → A k) => g (θ k)) s i f j).symm
    · have hzero : d.marginalD i t = 0 := le_antisymm (not_lt.mp hpos) (d.marginalD_nonneg i t)
      rw [hzero, zero_smul, zero_smul]
  unfold exAntePayoffFin
  simp_rw [hfiber, FinDist.marginalD_smul_expect_conditionalOnOrSelf, FinDist.expect_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.smul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- Ex-ante payoff is the marginal average of the player's interim payoffs. -/
lemma exAntePayoffFin_eq_sum (i : I) (s : G.PureStrategy) :
    G.exAntePayoffFin d i s =
      ∑ t, d.marginalD i t • G.interimPayoffActionFin d i t (s i t) s := by
  simpa only [Function.update_eq_self] using G.exAntePayoffFin_update d i s (s i)

end Finite

section Ordered

variable [AddCommGroup V] [Module ℝ V] [PartialOrder V]
  [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

/-- Finite Bayesian equilibrium is equivalent to every unilateral strategy deviation weakly
lowering ex-ante payoff. -/
theorem isBNEFin_iff_exAntePayoff_update_le (s : G.PureStrategy) :
    G.IsBNEFin d s ↔ ∀ i (f : Θ i → A i),
      G.exAntePayoffFin d i (update s i f) ≤ G.exAntePayoffFin d i s := by
  rw [G.isBNEFin_iff]
  constructor
  · intro h i f
    rw [G.exAntePayoffFin_update, G.exAntePayoffFin_eq_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases hmarginal_pos : 0 < d.marginalD i t
    · exact smul_le_smul_of_nonneg_left (h i t hmarginal_pos (f t)) hmarginal_pos.le
    · have hmarginal_zero : d.marginalD i t = 0 :=
        le_antisymm (le_of_not_gt hmarginal_pos) (d.marginalD_nonneg i t)
      simp [hmarginal_zero]
  · intro h i t hp a
    have hdeviation_payoff := h i (update (s i) t a)
    rw [G.exAntePayoffFin_update, G.exAntePayoffFin_eq_sum] at hdeviation_payoff
    have hpayoff_diff :
        (∑ t', d.marginalD i t' • G.interimPayoffActionFin d i t'
          (update (s i) t a t') s) -
        (∑ t', d.marginalD i t' • G.interimPayoffActionFin d i t' (s i t') s) =
        d.marginalD i t • (G.interimPayoffActionFin d i t a s -
          G.interimPayoffActionFin d i t (s i t) s) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
      · simp [smul_sub]
      · intro t' _ hne
        simp [Function.update_of_ne hne]
      · simp
    have hpayoff_diff_nonpos : d.marginalD i t • (G.interimPayoffActionFin d i t a s -
        G.interimPayoffActionFin d i t (s i t) s) ≤ 0 := by
      rw [← hpayoff_diff]
      exact sub_nonpos.mpr hdeviation_payoff
    apply sub_nonpos.mp
    exact (smul_le_smul_iff_of_pos_left hp).mp
      (by simpa only [smul_zero] using hpayoff_diff_nonpos)

end Ordered

section Measurable

variable [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]
    [∀ i, MeasurableSpace (A i)]

/-- Every strategy on finite discrete type spaces is measurable. -/
def toMeasurableStrategy (s : G.PureStrategy) : G.Strategy :=
  fun i => ⟨s i, measurable_of_countable _⟩

-- These finite-player and decidable-equality assumptions are not needed for the action equality.
omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (Θ i)] in
/-- Bundling measurability does not change the prescribed actions. -/
@[simp] lemma toMeasurableStrategy_apply (s : G.PureStrategy) (i : I) :
    (G.toMeasurableStrategy s i).1 = s i := rfl

-- The integral equality does not require decidable equality on type spaces.
omit [∀ i, DecidableEq (Θ i)] in
/-- Finite ex-ante expectations agree with the corresponding measurable-game integrals. -/
lemma exAntePayoffFin_eq_exAntePayoff [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (i : I) (s : G.PureStrategy) :
    G.exAntePayoffFin d i s = G.exAntePayoff d.toMeasure i (G.toMeasurableStrategy s) :=
  d.expect_eq_integral _

/-- Finite pure Bayesian equilibrium agrees with measurable equilibrium under the associated
probability measure. Neither finite action spaces nor full-support priors are required. -/
theorem isBNEFin_iff_isBNE [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (s : G.PureStrategy) :
    G.IsBNEFin d s ↔ G.IsBNE d.toMeasure (G.toMeasurableStrategy s) := by
  rw [G.isBNEFin_iff_exAntePayoff_update_le]
  constructor
  · intro h
    refine ⟨fun i => d.integrable_toMeasure _, ?_⟩
    intro i s' hs'
    have hstrategy_eq : s' = G.toMeasurableStrategy (update s i (s' i).1) := by
      funext j
      by_cases hji : j = i
      · subst j
        apply Subtype.ext
        simp [toMeasurableStrategy]
      · rw [hs'.1 j hji]
        apply Subtype.ext
        simp [toMeasurableStrategy, Function.update_of_ne hji]
    change G.exAntePayoff d.toMeasure i s' ≤
      G.exAntePayoff d.toMeasure i (G.toMeasurableStrategy s)
    rw [hstrategy_eq, ← G.exAntePayoffFin_eq_exAntePayoff, ← G.exAntePayoffFin_eq_exAntePayoff]
    exact h i (s' i).1
  · intro h i f
    rw [G.exAntePayoffFin_eq_exAntePayoff, G.exAntePayoffFin_eq_exAntePayoff]
    apply h.deviation_le i _
    refine ⟨?_, d.integrable_toMeasure _⟩
    intro j hji
    apply Subtype.ext
    simp [toMeasurableStrategy, Function.update_of_ne hji]

end Measurable

end MathEconLib.GameTheory.BayesianGame
