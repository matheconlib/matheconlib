/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib
public import MathEconLibTest.GameTheory.PointwiseInterimNonintegrability

/-!
# Guarded almost-everywhere interim best response

In the reciprocal-type model,
a strictly dominated alternative is assigned zero by the raw Bochner integral. Shifting both
action payoffs changes the raw comparison, but both games retain the safe strategy as a Bayesian
Nash equilibrium and fail the finite-conditional-payoff guard.

In the diagonal model, each fixed action has an integrable payoff outside a single null type.
At every own type, some action has a nonintegrable payoff. The action comparisons therefore
cannot share a conull set of own types.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set MathEconLib.GameTheory
open MathEconLib.GameTheory.BayesianPrior

namespace MathEconLibTest.GameTheory.GuardedAEInterim

namespace Contract

variable {I : Type*} {Θ A : I → Type*} [DecidableEq I]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (A i)]
  (G : BayesianGame I Θ A ℝ) (μ : Measure (∀ i, Θ i))
  (B : ConditionalBeliefs μ) (s : G.Strategy)

/-- Pin all action comparisons to the same conull set through the public import. -/
theorem guarded_iff_common_conull : G.IsAEInterimBestResponseWithIntegrablePayoffs μ B s ↔
    ∀ i, ∀ᵐ t ∂(marginalType μ i), ∀ a,
      Integrable (G.interimPayoffActionIntegrand i t a s) (B.opponents i t) ∧
        G.interimPayoffAction μ B i t a s ≤ G.interimPayoff μ B i t s :=
  G.isAEInterimBestResponseWithIntegrablePayoffs_iff μ B s

variable [IsProbabilityMeasure μ]

example [Countable I] [∀ i, StandardBorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
    (B' : ConditionalBeliefs μ) :
    G.IsAEInterimBestResponseWithIntegrablePayoffs μ B s ↔
      G.IsAEInterimBestResponseWithIntegrablePayoffs μ B' s :=
  G.isAEInterimBestResponseWithIntegrablePayoffs_iff_of_conditionalBeliefs μ B B' s

example [∀ i, StandardBorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
    [∀ i, StandardBorelSpace (A i)]
    (hmeas : ∀ i, Measurable (fun p : (∀ j, A j) × (∀ j, Θ j) ↦ G.payoff i p.1 p.2)) :
    G.HasIntegrableInterimDeviations μ B s ∧ G.IsBNE μ s ↔
      G.IncumbentPayoffsIntegrable μ s ∧ G.IsAEInterimBestResponseWithIntegrablePayoffs μ B s :=
  G.hasIntegrableInterimDeviations_and_isBNE_iff μ B hmeas s

end Contract

namespace PayoffShift

open PointwiseInterimNonintegrability

private def loss (x : ℝ) : ℝ := -1 - |x⁻¹|

private def shiftedGame (c : ℝ) : BayesianGame Bool TypeSpace ActionSpace ℝ where
  payoff i a θ := match i with
    | false => if a false = true then c + loss (θ true) else c
    | true => 0

private def safe (c : ℝ) : (shiftedGame c).Strategy := incumbent

private lemma safe_integrable (c : ℝ) :
    (shiftedGame c).IncumbentPayoffsIntegrable prior (safe c) := by
  intro i
  cases i
  · exact integrable_const c
  · exact integrable_const 0

private lemma safe_dominates (c : ℝ) (i : Bool) (a : ∀ j, ActionSpace j) (θ : ∀ j, TypeSpace j) :
    (shiftedGame c).payoff i a θ ≤
      (shiftedGame c).payoff i ((shiftedGame c).measurableActionProfile (safe c) θ) θ := by
  cases i
  · change (if a false = true then c + loss (θ true) else c) ≤ c
    cases a false
    · simp
    · rw [ite_eq_left rfl]
      unfold loss
      linarith only [abs_nonneg ((θ true)⁻¹)]
  · exact le_rfl

/-- Choosing the safe action certifies ex-ante equilibrium for every payoff shift. -/
private theorem safe_isBNE (c : ℝ) : (shiftedGame c).IsBNE prior (safe c) := by
  refine ((shiftedGame c).isBNE_iff prior (safe c)).mpr ⟨?_, safe_integrable c⟩
  intro i s' _ hs'
  unfold BayesianGame.exAntePayoff
  exact integral_mono hs' (safe_integrable c i)
    (fun θ ↦ safe_dominates c i ((shiftedGame c).measurableActionProfile s' θ) θ)

private lemma alternative_not_integrable_shifted (c : ℝ) :
    ¬ Integrable ((shiftedGame c).interimPayoffActionIntegrand false () true (safe c))
      (beliefs.opponents false ()) := by
  intro h
  have h_utility : (shiftedGame c).interimPayoffActionIntegrand false () true (safe c) =
      fun θo ↦ c + loss (θo ⟨true, by decide⟩) := by
    funext θo
    simp [BayesianGame.interimPayoffActionIntegrand, shiftedGame]
  rw [h_utility] at h
  have h_loss : Integrable (fun θo : OpponentProfile TypeSpace false ↦
      loss (θo ⟨true, by decide⟩)) (beliefs.opponents false ()) := by
    refine (h.sub (integrable_const c)).congr (Filter.Eventually.of_forall fun θo ↦ ?_)
    change c + loss (θo ⟨true, by decide⟩) - c = loss (θo ⟨true, by decide⟩)
    ring
  apply alternative_not_integrable
  have h_coord : Measurable (fun θo : OpponentProfile TypeSpace false ↦
      θo ⟨true, by decide⟩) := measurable_pi_apply _
  refine h_loss.mono h_coord.inv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θo ↦ ?_)
  rw [alternative_integrand, Real.norm_eq_abs, Real.norm_eq_abs]
  have h_neg : loss (θo ⟨true, by decide⟩) ≤ 0 := by
    unfold loss
    linarith only [abs_nonneg ((θo ⟨true, by decide⟩)⁻¹)]
  rw [abs_of_nonpos h_neg]
  unfold loss
  linarith

private lemma bad_interim_zero (c : ℝ) :
    (shiftedGame c).interimPayoffAction prior beliefs false () true (safe c) = 0 :=
  integral_undef (alternative_not_integrable_shifted c)

private lemma safe_interim (c : ℝ) :
    (shiftedGame c).interimPayoff prior beliefs false () (safe c) = c := by
  simp [BayesianGame.interimPayoff, BayesianGame.interimPayoffAction,
    BayesianGame.interimPayoffActionIntegrand, shiftedGame, safe, incumbent]

/-- Every payoff shift leaves the same nonintegrable rival. -/
private theorem not_guarded (c : ℝ) :
    ¬ (shiftedGame c).IsAEInterimBestResponseWithIntegrablePayoffs prior beliefs (safe c) := by
  intro h
  obtain ⟨t, ht⟩ := (h.1 false).exists
  cases t
  exact alternative_not_integrable_shifted c (ht true)

/-- The raw best-response test depends on an additive shift of utility. -/
private theorem raw_iff_nonnegative (c : ℝ) :
    (shiftedGame c).IsAEInterimBestResponse prior beliefs (safe c) ↔ 0 ≤ c := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (h false).exists
    cases t
    simpa only [bad_interim_zero, safe_interim] using ht true
  · intro hc i
    refine Filter.Eventually.of_forall fun t a ↦ ?_
    cases i
    · cases t
      cases a
      · exact le_rfl
      · simpa only [bad_interim_zero, safe_interim] using hc
    · exact le_rfl

end PayoffShift

namespace CommonConull

open PointwiseInterimNonintegrability (uniform reciprocal_not_integrable)

private def law (_ : Bool) : Measure ℝ := uniform

private instance (i : Bool) : IsProbabilityMeasure (law i) :=
  inferInstanceAs (IsProbabilityMeasure uniform)

private def prior : Measure (Bool → ℝ) := Measure.pi law

private instance : IsProbabilityMeasure prior :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi law))

private lemma independent_types : IsIndependentOfOpponents prior := by
  intro i
  have h_indep : iIndepFun (fun (j : Bool) (θ : Bool → ℝ) ↦ θ j) prior :=
    iIndepFun_pi (μ := law) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := iIndepFun.indepFun_set ({i} : Set Bool) {j | j ≠ i} (by simp) h_indep
    (fun j ↦ measurable_pi_apply j)
  exact h.comp (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Set Bool))) measurable_id

private def beliefs : ConditionalBeliefs prior := independentBeliefs independent_types

private def opponentType (θo : OpponentProfile (fun _ : Bool ↦ ℝ) false) : ℝ :=
  θo ⟨true, by decide⟩

private lemma measurable_opponentType : Measurable opponentType := measurable_pi_apply _

private lemma opponent_type_law (t : ℝ) :
    (beliefs.opponents false t).map opponentType = uniform := by
  change (prior.map (drop false)).map opponentType = uniform
  rw [Measure.map_map measurable_opponentType (measurable_drop false)]
  exact (measurePreserving_eval (μ := law) true).map_eq

private def game : BayesianGame Bool (fun _ ↦ ℝ) (fun _ ↦ ℝ) ℝ where
  payoff i a θ := if i then 0 else if a false = θ false then (θ true)⁻¹ else 0

private def strategy : game.Strategy := fun _ ↦ ⟨fun _ ↦ 2, measurable_const⟩

private lemma integrable_iff_ne (t a : ℝ) :
    Integrable (game.interimPayoffActionIntegrand false t a strategy) (beliefs.opponents false t)
      ↔ a ≠ t := by
  have h_eq : game.interimPayoffActionIntegrand false t a strategy =
      fun θo ↦ if a = t then (opponentType θo)⁻¹ else 0 := by
    funext θo
    simp [BayesianGame.interimPayoffActionIntegrand, game, opponentType]
  rw [h_eq]
  by_cases h : a = t
  · simp only [ite_eq_left h]
    refine ⟨?_, fun hne ↦ (hne h).elim⟩
    intro hint
    have h_inv : Integrable (fun x : ℝ ↦ x⁻¹) uniform := by
      rw [← opponent_type_law t]
      exact (integrable_map_measure measurable_id.inv.aestronglyMeasurable
        measurable_opponentType.aemeasurable).mpr hint
    exact (reciprocal_not_integrable h_inv).elim
  · simp [h]

/-- Every fixed action has an integrable conditional payoff at almost every own type. -/
private theorem each_action_ae_integrable (a : ℝ) :
    ∀ᵐ t ∂(marginalType prior false),
      Integrable (game.interimPayoffActionIntegrand false t a strategy)
        (beliefs.opponents false t) := by
  have h_marginal : marginalType prior false = uniform :=
    (measurePreserving_eval (μ := law) false).map_eq
  rw [h_marginal]
  have h_null : uniform {a} = 0 := by
    rw [PointwiseInterimNonintegrability.uniform,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton a)
  have h_ae : ∀ᵐ t ∂uniform, t ∉ ({a} : Set ℝ) := ae_iff.mpr (by simpa using h_null)
  filter_upwards [h_ae] with t ht
  exact (integrable_iff_ne t a).2 (fun h ↦ ht (by simpa using h.symm))

/-- The diagonal prevents a conull set of types with integrability for all actions. -/
private theorem not_hasIntegrableInterimDeviations :
    ¬ game.HasIntegrableInterimDeviations prior beliefs strategy := by
  intro h
  obtain ⟨t, ht⟩ := (h false).exists
  exact ((integrable_iff_ne t t).1 (ht t)) rfl

/-- The guarded interim predicate rejects the failed coverage. -/
example : ¬ game.IsAEInterimBestResponseWithIntegrablePayoffs prior beliefs strategy :=
  fun h ↦ not_hasIntegrableInterimDeviations h.1

end CommonConull

end MathEconLibTest.GameTheory.GuardedAEInterim

end
