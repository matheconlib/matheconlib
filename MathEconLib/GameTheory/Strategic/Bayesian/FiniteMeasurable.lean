/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Finite
public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.Interim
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
* `BayesianGame.interimPayoffActionFin_eq_interimPayoffAction`,
  `BayesianGame.interimPayoffFin_eq_interimPayoff`: At a positive-marginal type, finite interim
  payoffs equal measurable interim payoffs under any selected conditional beliefs.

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
  -- Group type profiles by player `i`'s own type, then compare each fiber with its interim payoff.
  unfold exAntePayoffFin
  rw [FinDist.expect_eq_sum, ← Finset.sum_fiberwise Finset.univ (fun θ : ∀ j, Θ j => θ i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hpos : 0 < d.marginalD i t
  · rw [G.interimPayoffActionFin_eq_expect_conditionalOn d i t (f t) s hpos,
      FinDist.expect_conditionalOn, smul_smul, FinDist.probEvent_coordFiber,
      mul_inv_cancel₀ hpos.ne', one_smul]
    refine Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun θ hθ => ?_
    have hθ' : θ i = t := (Finset.mem_filter.mp hθ).2
    rw [FinDist.pmf_eq_coe]
    subst hθ'
    congr 2
    funext j
    exact Function.apply_update (fun k (g : Θ k → A k) => g (θ k)) s i f j
  · -- On a null fiber every joint weight vanishes, matching the zero interim payoff.
    have hzero : d.marginalD i t = 0 := le_antisymm (not_lt.mp hpos) (d.marginalD_nonneg i t)
    rw [hzero, zero_smul]
    refine Finset.sum_eq_zero fun θ hθ => ?_
    have hd := d.marginalD_mul_condProbD i t θ
    rw [hzero, zero_mul, ite_eq_left (Finset.mem_filter.mp hθ).2] at hd
    rw [FinDist.pmf_eq_coe, ← hd, zero_smul]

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

open BayesianPrior

/-! ### Finite and measurable interim payoffs

At an own type with positive marginal probability, every selected version of conditional beliefs is
the prior conditioned on that type and projected to opponents' types. The finite interim payoff is
therefore the measurable interim payoff under any `ConditionalBeliefs`. At null types the finite
payoff keeps its zero totalization, while the measurable payoff depends on the selected beliefs. -/

/-- **Finite and measurable deviating interim payoffs.** At a type with positive marginal
probability, the finite interim payoff from action `a` equals the measurable interim payoff under
any selected conditional beliefs. -/
theorem interimPayoffActionFin_eq_interimPayoffAction [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (B : ConditionalBeliefs d.toMeasure) (i : I) (t : Θ i) (a : A i)
    (s : G.PureStrategy) (hpos : 0 < d.marginalD i t) :
    G.interimPayoffActionFin d i t a s =
      G.interimPayoffAction d.toMeasure B i t a (G.toMeasurableStrategy s) := by
  have hfiber : MeasurableSet {θ : ∀ j, Θ j | θ i = t} :=
    measurable_pi_apply i (measurableSet_singleton t)
  have hprob : 0 < d.probEvent {θ | θ i = t} := by rwa [FinDist.probEvent_coordFiber]
  have hmass : d.toMeasure {θ | θ i = t} ≠ 0 := by
    rw [d.toMeasure_apply hfiber]
    exact (ENNReal.ofReal_pos.mpr hprob).ne'
  -- Write both sides as integrals under the conditioned prior, then compare on the type fiber.
  rw [G.interimPayoffActionFin_eq_expect_conditionalOn d i t a s hpos, FinDist.expect_eq_integral,
    FinDist.toMeasure_conditionalOn d hfiber hprob, interimPayoffAction,
    B.opponents_eq_map_cond i hmass,
    integral_map (measurable_drop i).aemeasurable .of_discrete]
  refine integral_congr_ae ?_
  filter_upwards [ProbabilityTheory.ae_cond_mem hfiber] with θ (hθ : θ i = t)
  subst hθ
  simp only [interimPayoffActionIntegrand, insert_drop]
  rfl

/-- **Finite and measurable prescribed interim payoffs.** At a type with positive marginal
probability, the finite interim payoff under `s` equals the measurable interim payoff under any
selected conditional beliefs. -/
theorem interimPayoffFin_eq_interimPayoff [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (B : ConditionalBeliefs d.toMeasure) (i : I) (t : Θ i)
    (s : G.PureStrategy) (hpos : 0 < d.marginalD i t) :
    G.interimPayoffFin d i t s = G.interimPayoff d.toMeasure B i t (G.toMeasurableStrategy s) := by
  rw [G.interimPayoffFin_eq_interimPayoffActionFin,
    G.interimPayoffActionFin_eq_interimPayoffAction d B i t (s i t) s hpos]
  rfl

end Measurable

end MathEconLib.GameTheory.BayesianGame
