/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Finite Bayes correlated equilibrium

A mediator draws a joint action recommendation after observing the payoff state and the original
signal profile. Each player responds to their own signal and recommendation. The original signals
and the recommended actions can both be correlated across players.

`isObedient_iff_isNash_follow` characterizes obedience by optimality of following against every
deterministic unilateral response. Weighting the local comparison by its observation probability
gives zero slack at a null observation. On positive observations the slack has the same sign
as the conditional payoff difference. Bergemann and Morris assume a full-support common prior;
this formalization also permits zero-prior states, where the ex-ante weighted obedience
inequalities remain valid.

## References

Dirk Bergemann and Stephen Morris (2016), *Bayes correlated equilibrium and the comparison of
information structures in games*, Theoretical Economics **11**, 487–522, Definitions 1–2.
[DOI](https://doi.org/10.3982/TE1808).

The finite standalone development by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz is registered as
[Palomar v1](https://data.palomar-registry.org/entries/PALOMAR-2026-10-02-000007-v1.json).
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.BayesCorrelated

open MathEconLib.Probability
open BigOperators

variable {I Ω : Type*} {T A : I → Type*}
  [Fintype I] [DecidableEq I] [Fintype Ω]
  [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]
  (G : Ω → StrategicGame I A ℝ) (ψ : FinDist Ω)
  (π : Ω → FinDist (∀ j, T j)) (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j))

/-- Joint ex-ante law of the state, original signal profile and recommended action profile. -/
def exAnteLaw : FinDist (Ω × ((j : I) → T j) × ((j : I) → A j)) :=
  ⟨fun x ↦ ψ.pmf x.1 * (π x.1).pmf x.2.1 * (σ x.1 x.2.1).pmf x.2.2,
   fun x ↦ mul_nonneg (mul_nonneg (ψ.nonneg _) ((π _).nonneg _)) ((σ _ _).nonneg _), by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, FinDist.sum_one, mul_one]⟩

/-- Mass of a particular state, signal profile and recommendation profile. -/
@[simp] theorem exAnteLaw_apply (ω : Ω) (t : (j : I) → T j) (a : (j : I) → A j) :
    exAnteLaw ψ π σ (ω, t, a) = ψ ω * π ω t * σ ω t a := rfl

/-- Integrating the joint law amounts to drawing the state, signals and recommendations in order. -/
theorem exAnteLaw_expect {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f : Ω × ((j : I) → T j) × ((j : I) → A j) → V) :
    (exAnteLaw ψ π σ).expect f =
      ψ.expect fun ω ↦ (π ω).expect fun t ↦ (σ ω t).expect fun a ↦ f (ω, t, a) := by
  simp only [FinDist.expect_eq_sum, Fintype.sum_prod_type, Finset.smul_sum, exAnteLaw,
    FinDist.pmf, ← mul_smul, mul_assoc]

/-- The event that player `i` receives a given signal and recommendation. -/
abbrev observation (i : I) (s : T i) (r : A i) :
    Set (Ω × ((j : I) → T j) × ((j : I) → A j)) := {x | x.2.1 i = s ∧ x.2.2 i = r}

/-- Probability that player `i` observes the original signal `s` and the recommendation `r`. -/
def observationMass (i : I) (s : T i) (r : A i) : ℝ := by
  classical exact (exAnteLaw ψ π σ).probEvent (observation i s r)

open Classical in
/-- The observation probability is the nested expectation of its indicator. -/
theorem observationMass_eq_expect (i : I) (s : T i) (r : A i) :
    observationMass ψ π σ i s r =
      ψ.expect fun ω ↦ (π ω).expect fun t ↦ (σ ω t).expect fun a ↦
        if t i = s ∧ a i = r then (1 : ℝ) else 0 := by
  classical
  calc
    _ = (exAnteLaw ψ π σ).expect (fun x ↦ if x ∈ observation i s r then (1 : ℝ) else 0) := by
      simp only [observationMass, FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum,
        smul_eq_mul, mul_ite, mul_one, mul_zero, FinDist.pmf_eq_coe]
    _ = _ := by simp only [exAnteLaw_expect, observation, Set.mem_ofPred_eq]

/-- Probability-weighted payoff from following minus switching to `b`, on one's observation
`(s,r)`. All other players follow their own recommendations. -/
def obedienceSlack (i : I) (s : T i) (r b : A i) : ℝ := by
  classical
  exact (exAnteLaw ψ π σ).expect fun x ↦ if x ∈ observation i s r then
    (G x.1).payoff i x.2.2 - (G x.1).payoff i (Function.update x.2.2 i b) else 0

open Classical in
/-- Compute the local slack by successive draws from the prior, signal and decision rows. -/
theorem obedienceSlack_eq_expect (i : I) (s : T i) (r b : A i) :
    obedienceSlack G ψ π σ i s r b =
      ψ.expect fun ω ↦ (π ω).expect fun t ↦ (σ ω t).expect fun a ↦
        if t i = s ∧ a i = r then (G ω).payoff i a - (G ω).payoff i (Function.update a i b)
        else 0 := by
  simp only [obedienceSlack, exAnteLaw_expect, observation, Set.mem_ofPred_eq]

/-- At a null observation every unilateral switch has zero weighted slack. -/
theorem obedienceSlack_eq_zero_of_observationMass_eq_zero (i : I) (s : T i) (r b : A i)
    (h : observationMass ψ π σ i s r = 0) : obedienceSlack G ψ π σ i s r b = 0 := by
  classical
  let μ := exAnteLaw ψ π σ
  let E := observation (Ω := Ω) i s r
  have hmass : (∑ x ∈ Finset.univ.filter (· ∈ E), μ x) = 0 := h
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ E
  · have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ μ.nonneg y)).mp hmass x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    change μ.pmf x • _ = 0
    rw [hx0, zero_smul]
  · change μ.pmf x • (if x ∈ E then _ else 0) = 0
    simp [hx]

/-- Conditional payoff from playing `b` on the observed pair, with opponents following.
The given observation must have positive probability. -/
def conditionalPayoff (i : I) (s : T i) (r b : A i) (h : 0 < observationMass ψ π σ i s r) : ℝ := by
  classical
  exact ((exAnteLaw ψ π σ).conditionalOn (observation i s r) h).expect fun x ↦
    (G x.1).payoff i (Function.update x.2.2 i b)

/-- The recommendation rule is obedient when all its local slacks are nonnegative. -/
def IsObedient : Prop := ∀ i s r b, 0 ≤ obedienceSlack G ψ π σ i s r b

/-- Strategic game of deterministic responses to each player's private signal and recommendation. -/
def responseGame : StrategicGame I (fun i ↦ T i → A i → A i) ℝ where
  payoff i f := (exAnteLaw ψ π σ).expect fun x ↦
    (G x.1).payoff i (fun j ↦ f j (x.2.1 j) (x.2.2 j))

/-- Ex-ante payoff of a response profile under the common prior and the two normalized kernels. -/
theorem responseGame_payoff (i : I) (f : (j : I) → T j → A j → A j) :
    (responseGame G ψ π σ).payoff i f =
      ψ.expect fun ω ↦ (π ω).expect fun t ↦ (σ ω t).expect fun a ↦
        (G ω).payoff i (fun j ↦ f j (t j) (a j)) :=
  exAnteLaw_expect ψ π σ _

private lemma expect_sub {X : Type*} [Fintype X] (p : FinDist X) (f g : X → ℝ) :
    p.expect f - p.expect g = p.expect (fun x ↦ f x - g x) := by
  simp only [FinDist.expect_eq_sum, smul_sub, Finset.sum_sub_distrib]

private lemma sum_expect {X K : Type*} [Fintype X] [Fintype K] (p : FinDist X)
    (f : K → X → ℝ) : ∑ k, p.expect (f k) = p.expect (fun x ↦ ∑ k, f k x) := by
  simp only [FinDist.expect_eq_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- On a positive observation, following has at least the conditional payoff of switching to
`b` exactly when the weighted slack is nonnegative. -/
theorem obedienceSlack_nonneg_iff_conditionalPayoff_le (i : I) (s : T i) (r b : A i)
    (h : 0 < observationMass ψ π σ i s r) :
    0 ≤ obedienceSlack G ψ π σ i s r b ↔
      conditionalPayoff G ψ π σ i s r b h ≤ conditionalPayoff G ψ π σ i s r r h := by
  classical
  let μ := exAnteLaw ψ π σ
  let E := observation (Ω := Ω) i s r
  have hpos : 0 < μ.probEvent E := h
  have scaled : obedienceSlack G ψ π σ i s r b = μ.probEvent E *
      (conditionalPayoff G ψ π σ i s r r h - conditionalPayoff G ψ π σ i s r b h) := by
    unfold conditionalPayoff
    rw [expect_sub]
    change _ = μ.probEvent E * (μ.conditionalOn E hpos).expect fun x ↦
      (G x.1).payoff i (Function.update x.2.2 i r) - (G x.1).payoff i (Function.update x.2.2 i b)
    rw [FinDist.expect_conditionalOn, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    unfold obedienceSlack
    rw [FinDist.expect_eq_sum]
    simp_rw [smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hr : x.2.2 i = r := (Finset.mem_filter.mp hx).2.2
    rw [FinDist.pmf_eq_coe, show Function.update x.2.2 i r = x.2.2 by
      rw [← hr, Function.update_eq_self]]
  rw [scaled, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- A unilateral response only changes the realized action of the responding player. -/
private lemma follow_sub_response (i : I) (d : T i → A i → A i) :
    (responseGame G ψ π σ).payoff i (fun _ _ r ↦ r) -
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d) =
      (exAnteLaw ψ π σ).expect fun x ↦ (G x.1).payoff i x.2.2 -
        (G x.1).payoff i (Function.update x.2.2 i (d (x.2.1 i) (x.2.2 i))) := by
  have realized (t : ∀ j, T j) (a : ∀ j, A j) :
      (fun j ↦ Function.update (fun j (_ : T j) (r : A j) ↦ r) i d j (t j) (a j)) =
        Function.update a i (d (t i) (a i)) := by
    funext j
    exact Function.apply_update (fun j (f : T j → A j → A j) ↦ f (t j) (a j))
      (fun j (_ : T j) (r : A j) ↦ r) i d j
  simp only [responseGame, expect_sub, realized]

/-- Obedience is equivalent to following being a Nash equilibrium among all deterministic
responses to one's own signal and recommended action. -/
theorem isObedient_iff_isNash_follow :
    IsObedient G ψ π σ ↔ (responseGame G ψ π σ).IsNash (fun _ _ r ↦ r) := by
  classical
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h i d
    apply sub_nonneg.mp
    rw [follow_sub_response]
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun s _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ h i s r (d s r)
    simpa only [obedienceSlack, observation, Set.mem_ofPred_eq, sum_expect, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      using hsum
  · intro h i s r b
    let d (s' : T i) (r' : A i) := if s' = s ∧ r' = r then b else r'
    have hdev := sub_nonneg.mpr (h i d)
    rw [follow_sub_response] at hdev
    convert hdev using 1
    unfold obedienceSlack
    congr 1
    funext x
    by_cases e : x.2.1 i = s ∧ x.2.2 i = r
    · simp [observation, d, e]
    · simp [observation, d, e, Function.update_eq_self]

end MathEconLib.GameTheory.BayesCorrelated
