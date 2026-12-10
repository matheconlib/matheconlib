/-
Copyright (c) 2026 Daniel Lyng, Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Jingyuan Li
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.FiniteMeasurable

/-!
# Finite Bayesian equilibrium examples

An asymmetric game has different finite type spaces and infinite action spaces for its players. The
examples distinguish positive-probability and null types, identify the same equilibrium under
finite and measurable priors, and show the direction of equilibrium transport under action maps.

## Main definitions

* `asymmetric`: a two-player game with different finite type spaces and infinite action spaces.
* `prior`: a common prior concentrated at the lowest type profile.
* `original` and `restriction`: a one-player game and a restriction to a suboptimal action.

## Main statements

* `asymmetric_isBNEFin`: best responses on positive-probability types form an equilibrium.
* `interimPayoffFin_thetaZero`, `interimPayoff_deviation_gain_thetaZero`: on the positive fiber,
  the prescribed payoff is one and deviating to `1` loses one under the same conditional prior.
* `original_isBNEFin_comapActions`, `original_not_isBNEFin_mapPureStrategy`: restricting actions
  need not preserve equilibrium in the reverse direction.

## Tags

bayesian game, finite types, null types, equilibrium, action restriction
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability Function MeasureTheory

namespace MathEconLibTest.FiniteBayesian

/-- Player `true` has two types, and player `false` has three. -/
def Theta (i : Bool) := Fin (if i then 2 else 3)

/-- Player `true` chooses a natural number, and player `false` chooses an integer. -/
def Action (i : Bool) := if i then ℕ else ℤ

/-- Each player has finitely many types. -/
instance (i : Bool) : Fintype (Theta i) := by cases i <;> dsimp [Theta] <;> infer_instance

/-- Equality of each player's types is decidable. -/
instance (i : Bool) : DecidableEq (Theta i) := by cases i <;> dsimp [Theta] <;> infer_instance

/-- Equality of each player's actions is decidable. -/
instance (i : Bool) : DecidableEq (Action i) := by cases i <;> dsimp [Action] <;> infer_instance

/-- Every subset of a player's type space is measurable. -/
instance (i : Bool) : MeasurableSpace (Theta i) := ⊤

/-- Every singleton type is measurable. -/
instance (i : Bool) : MeasurableSingletonClass (Theta i) := ⟨fun _ ↦ trivial⟩

/-- Every subset of a player's action space is measurable. -/
instance (i : Bool) : MeasurableSpace (Action i) := ⊤

/-- The type profile assigning zero to each player. -/
def thetaZero (i : Bool) : Theta i := ⟨0, by cases i <;> decide⟩

/-- The action zero in each player's action space. -/
def zeroAction (i : Bool) : Action i := by cases i <;> dsimp [Action] <;> exact 0

/-- Each player earns one from its zero action and zero otherwise. -/
def asymmetric : BayesianGame Bool Theta Action ℝ where
  payoff i a _ := if a i = zeroAction i then 1 else 0

/-- The common prior is degenerate at the lowest types. -/
def prior : FinDist (∀ i, Theta i) := FinDist.pure thetaZero

/-- All types choose their player's payoff-maximizing action. -/
def strategy : asymmetric.PureStrategy := fun i _ ↦ zeroAction i

/-- Each player's zero type has marginal probability one. -/
example (i : Bool) : prior.marginalD i (thetaZero i) = 1 := by simp [prior]

/-- A null type has no finite interim incentive constraint. -/
example (a : Action true) :
    asymmetric.interimPayoffActionFin prior true ⟨1, by decide⟩ a strategy = 0 := by
  apply asymmetric.interimPayoffActionFin_eq_zero_of_marginal_not_pos
  have hn : thetaZero true ≠ (⟨1, by decide⟩ : Theta true) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [thetaZero] at hv
  change ¬ 0 < (FinDist.pure thetaZero).marginalD true (⟨1, by decide⟩ : Theta true)
  erw [FinDist.marginalD_pure, ite_eq_right hn]
  exact lt_irrefl 0

/-- Both players maximize payoff at the only positive-probability type. -/
theorem asymmetric_isBNEFin : asymmetric.IsBNEFin prior strategy := by
  rw [asymmetric.isBNEFin_iff]
  intro i t hp a
  have ht : thetaZero i = t := by
    by_contra h
    simp [prior, h] at hp
  subst t
  rw [show prior = FinDist.pure thetaZero from rfl]
  rw [asymmetric.interimPayoffActionFin_pure, asymmetric.interimPayoffActionFin_pure]
  simp only [asymmetric, update_self, strategy]
  split_ifs <;> norm_num

/-- The same profile satisfies the measurable equilibrium definition. -/
example : asymmetric.IsBNE prior.toMeasure (asymmetric.toMeasurableStrategy strategy) :=
  (asymmetric.isBNEFin_iff_isBNE prior strategy).mp asymmetric_isBNEFin

/-- Finite and integral ex-ante payoffs agree for heterogeneous infinite action spaces. -/
example (i : Bool) : asymmetric.exAntePayoffFin prior i strategy =
    asymmetric.exAntePayoff prior.toMeasure i (asymmetric.toMeasurableStrategy strategy) :=
  asymmetric.exAntePayoffFin_eq_exAntePayoff prior i strategy

/-- A many-to-one action map preserves equilibrium in the pullback direction. -/
example (s : (asymmetric.comapActions (fun i (_ : Bool) ↦ zeroAction i)).PureStrategy) :
    (asymmetric.comapActions (fun i (_ : Bool) ↦ zeroAction i)).IsBNEFin prior s := by
  apply asymmetric.isBNEFin_comapActions
  exact asymmetric_isBNEFin

/-! ### Interim payoffs as conditional expectations -/

/-- The zero type of player `true` has marginal probability one. -/
lemma prior_marginalD_thetaZero_true : prior.marginalD true (thetaZero true) = 1 := by
  simp [prior]

/-- A second type of player `true`, which the prior never draws. -/
def thetaOne : Theta true := ⟨1, by decide⟩

/-- The two types of player `true` differ. -/
lemma thetaZero_ne_thetaOne : thetaZero true ≠ thetaOne := by
  intro h
  have hv := congrArg Fin.val h
  norm_num [thetaZero, thetaOne] at hv

/-- The second type of player `true` has marginal probability zero. -/
lemma prior_marginalD_thetaOne : prior.marginalD true thetaOne = 0 := by
  change (FinDist.pure thetaZero).marginalD true thetaOne = 0
  erw [FinDist.marginalD_pure, ite_eq_right thetaZero_ne_thetaOne]

/-- The action `1` of player `true`, which earns nothing. -/
def oneAction : Action true := (1 : ℕ)

lemma oneAction_ne_zeroAction : oneAction ≠ zeroAction true := Nat.one_ne_zero

/-- Positive fiber: under the prior conditioned on the zero type, the prescribed zero action earns
payoff one. -/
theorem interimPayoffFin_thetaZero :
    asymmetric.interimPayoffFin prior true (thetaZero true) strategy = 1 := by
  rw [asymmetric.interimPayoffFin_eq_expect_conditionalOn prior true (thetaZero true) strategy
    (by rw [prior_marginalD_thetaZero_true]; norm_num)]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun θ _ => by
    simp [asymmetric, strategy, BayesianGame.actionProfile]

/-- **Prescribed versus deviating payoff on the positive fiber.** Deviating from the zero action to
`1` lowers interim payoff by one, with both payoffs computed under the same conditional prior. -/
theorem interimPayoff_deviation_gain_thetaZero :
    asymmetric.interimPayoffActionFin prior true (thetaZero true) oneAction strategy -
      asymmetric.interimPayoffFin prior true (thetaZero true) strategy = -1 := by
  rw [asymmetric.interimPayoffActionFin_sub_eq_expect_conditionalOn prior true (thetaZero true)
    oneAction strategy (by rw [prior_marginalD_thetaZero_true]; norm_num)]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun θ _ => by
    simp [asymmetric, strategy, BayesianGame.actionProfile, oneAction_ne_zeroAction]

/-- Null fiber: the interim payoff keeps its zero totalization. -/
example : asymmetric.interimPayoffFin prior true thetaOne strategy = 0 := by
  rw [asymmetric.interimPayoffFin_eq_interimPayoffActionFin prior true thetaOne strategy]
  apply asymmetric.interimPayoffActionFin_eq_zero_of_marginal_not_pos
  rw [prior_marginalD_thetaOne]
  exact lt_irrefl 0

/-- Null fiber: conditioning through `conditionalOnOrSelf` falls back to the prior, which gives
payoff one rather than the totalized zero. This is why the bridges assume positive mass. -/
example : (prior.conditionalOnOrSelf {θ | θ true = thetaOne}).expect
    (fun θ => asymmetric.payoff true (asymmetric.actionProfile strategy θ) θ) = 1 := by
  rw [FinDist.conditionalOnOrSelf_eq_self_of_zero _ _
    (by rw [FinDist.probEvent_coordFiber, prior_marginalD_thetaOne])]
  simp [prior, FinDist.expect_pure, asymmetric, strategy, BayesianGame.actionProfile]

/-! ### A positive fiber with nontrivial normalization

`mixedPrior` puts mass `1/2` on the lowest profile and `1/2` on the profile where player `true`
has its second type, so each type of player `true` has marginal mass `1/2`. Under `typeStrategy`,
player `true` plays the zero action only at its zero type, so its payoff differs inside and
outside each fiber. Conditioned on the zero type its payoff is `1`, while the unconditional payoff
and the fiber sum before normalization are both `1/2`. At the second type, deviating to the zero
action gains `1`, so `typeStrategy` is not an equilibrium. -/

/-- The profile in which player `true` has its second type and player `false` its zero type. -/
def thetaMixed : ∀ i, Theta i := update thetaZero true thetaOne

/-- The weight `1/2`. -/
noncomputable def halfWeight : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Equal weight on the lowest profile and on `thetaMixed`. -/
noncomputable def mixedPrior : FinDist (∀ i, Theta i) :=
  FinDist.mixture halfWeight (FinDist.pure thetaZero) (FinDist.pure thetaMixed)

/-- Player `true` plays the zero action only at its zero type; player `false` always does. -/
def typeStrategy : asymmetric.PureStrategy := fun i => match i with
  | true => fun t => if t = thetaZero true then zeroAction true else oneAction
  | false => fun _ => zeroAction false

/-- Under `mixedPrior`, player `true`'s marginal averages the two point masses. -/
lemma mixedPrior_marginalD_true (t : Theta true) :
    mixedPrior.marginalD true t =
      1 / 2 * (if thetaZero true = t then 1 else 0) + 1 / 2 * (if thetaOne = t then 1 else 0) := by
  have hmix : ∀ d₁ d₂ : FinDist (∀ i, Theta i),
      (FinDist.mixture halfWeight d₁ d₂).marginalD true t =
        1 / 2 * d₁.marginalD true t + 1 / 2 * d₂.marginalD true t := by
    intro d₁ d₂
    simp only [FinDist.marginalD, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      Finset.sum_add_distrib, ← Finset.mul_sum, halfWeight]
    norm_num
  rw [mixedPrior, hmix, FinDist.marginalD_pure, FinDist.marginalD_pure, thetaMixed, update_self]

lemma mixedPrior_marginalD_thetaZero : mixedPrior.marginalD true (thetaZero true) = 1 / 2 := by
  rw [mixedPrior_marginalD_true]
  simp [Ne.symm thetaZero_ne_thetaOne]

lemma mixedPrior_marginalD_thetaOne : mixedPrior.marginalD true thetaOne = 1 / 2 := by
  rw [mixedPrior_marginalD_true]
  simp [thetaZero_ne_thetaOne]

/-- Conditioned on its zero type, player `true` earns payoff `1`. -/
theorem mixed_interimPayoffFin_thetaZero :
    asymmetric.interimPayoffFin mixedPrior true (thetaZero true) typeStrategy = 1 := by
  rw [asymmetric.interimPayoffFin_eq_expect_conditionalOn mixedPrior true (thetaZero true)
    typeStrategy (by rw [mixedPrior_marginalD_thetaZero]; norm_num)]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun θ hθ => by
    have hθ' : θ true = thetaZero true := hθ
    simp [asymmetric, typeStrategy, BayesianGame.actionProfile, hθ']

/-- Unconditionally, player `true` earns `1` only on the lowest profile, so its ex-ante payoff is
`1/2`, not the conditional payoff `1`. -/
theorem mixed_exAntePayoffFin :
    asymmetric.exAntePayoffFin mixedPrior true typeStrategy = 1 / 2 := by
  simp [BayesianGame.exAntePayoffFin, mixedPrior, halfWeight, FinDist.expect_mixture,
    FinDist.expect_pure, asymmetric, typeStrategy, BayesianGame.actionProfile, thetaMixed,
    Ne.symm thetaZero_ne_thetaOne, oneAction_ne_zeroAction]

/-- Before dividing by the marginal mass `1/2`, the fiber sum is `1/2`, not the conditional
payoff `1`. -/
example : ∑ θ ∈ Finset.univ.filter (fun θ : ∀ i, Theta i => θ ∈ {θ | θ true = thetaZero true}),
    mixedPrior θ • asymmetric.payoff true (asymmetric.actionProfile typeStrategy θ) θ = 1 / 2 := by
  have hpos : 0 < mixedPrior.probEvent {θ | θ true = thetaZero true} := by
    rw [FinDist.probEvent_coordFiber, mixedPrior_marginalD_thetaZero]
    norm_num
  have h := FinDist.expect_conditionalOn mixedPrior _ hpos
    (fun θ => asymmetric.payoff true (asymmetric.actionProfile typeStrategy θ) θ)
  rw [← asymmetric.interimPayoffFin_eq_expect_conditionalOn mixedPrior true (thetaZero true)
      typeStrategy (by rw [mixedPrior_marginalD_thetaZero]; norm_num),
    mixed_interimPayoffFin_thetaZero, FinDist.probEvent_coordFiber,
    mixedPrior_marginalD_thetaZero, smul_eq_mul] at h
  linarith

/-- **A profitable deviation on a positive fiber.** At its second type, player `true` gains `1`
by switching to the zero action, computed under the posterior on that type. -/
theorem mixed_deviation_gain_thetaOne :
    asymmetric.interimPayoffActionFin mixedPrior true thetaOne (zeroAction true) typeStrategy -
      asymmetric.interimPayoffFin mixedPrior true thetaOne typeStrategy = 1 := by
  rw [asymmetric.interimPayoffActionFin_sub_eq_expect_conditionalOn mixedPrior true thetaOne
    (zeroAction true) typeStrategy (by rw [mixedPrior_marginalD_thetaOne]; norm_num)]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun θ hθ => by
    have hθ' : θ true = thetaOne := hθ
    simp [asymmetric, typeStrategy, BayesianGame.actionProfile, hθ',
      Ne.symm thetaZero_ne_thetaOne, oneAction_ne_zeroAction]

/-- The profitable deviation shows that `typeStrategy` is not a Bayesian Nash equilibrium. -/
example : ¬ asymmetric.IsBNEFin mixedPrior typeStrategy := by
  intro h
  have hle := (asymmetric.isBNEFin_iff mixedPrior typeStrategy).mp h true thetaOne
    (by rw [mixedPrior_marginalD_thetaOne]; norm_num) (zeroAction true)
  have hgain := mixed_deviation_gain_thetaOne
  rw [asymmetric.interimPayoffFin_eq_interimPayoffActionFin mixedPrior true thetaOne
    typeStrategy] at hgain
  linarith

/-- A one-player game strictly prefers zero to every other natural number. -/
def original : BayesianGame Unit (fun _ ↦ Unit) (fun _ ↦ ℕ) ℝ where
  payoff _ a _ := if a () = 0 then 1 else 0

/-- A restricted action map makes only the suboptimal action available. -/
def restriction : ∀ _ : Unit, Bool → ℕ := fun _ _ ↦ 1

/-- Restriction is noninjective. -/
example : restriction () false = restriction () true := rfl

/-- Choosing `false` is an equilibrium when both restricted actions give the same payoff. -/
theorem original_isBNEFin_comapActions : (original.comapActions restriction).IsBNEFin
    (FinDist.pure (fun _ ↦ ())) (fun _ _ ↦ false) := by
  rw [BayesianGame.isBNEFin_iff]
  intro i t _ a
  cases i
  cases t
  rw [BayesianGame.interimPayoffActionFin_pure, BayesianGame.interimPayoffActionFin_pure]
  simp [original, BayesianGame.comapActions, restriction]

/-- An equilibrium in the restricted game need not be an equilibrium in the original game. -/
theorem original_not_isBNEFin_mapPureStrategy : ¬ original.IsBNEFin (FinDist.pure (fun _ ↦ ()))
    (original.mapPureStrategy restriction (fun _ _ ↦ false)) := by
  intro h
  have hc := (original.isBNEFin_iff _ _).mp h () () (by simp) 0
  rw [original.interimPayoffActionFin_pure, original.interimPayoffActionFin_pure] at hc
  norm_num [original, BayesianGame.mapPureStrategy, restriction] at hc

end MathEconLibTest.FiniteBayesian
