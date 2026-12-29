/-
Copyright (c) 2026 Arthur Freitas Ramos, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Yuanhongde Wang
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
gives zero slack at a null observation. On positive observations the slack is the observation
probability times the conditional payoff difference (`obedienceSlack_eq_observationMass_mul`), so
it has the same sign. Bergemann and Morris assume a full-support common prior;
this formalization also permits zero-prior states, where the ex-ante weighted obedience
inequalities remain valid.

Against followers, `isGreatest_response_payoff_sub` gives the exact loss of a response relative
to a best response. The weighted local bounds in `response_payoff_le_follow_add` imply that
following loses at most `δ` in ex-ante payoff, without conditioning on null observations.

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

open Classical in
/-- The local slack is the observation mass times the totalized conditional expectation of the
payoff from playing the recommendation `r` minus the payoff from switching to `b`. This holds
for null observations too, where both sides vanish. -/
private lemma obedienceSlack_eq_probEvent_smul (i : I) (s : T i) (r b : A i) :
    obedienceSlack G ψ π σ i s r b =
      (exAnteLaw ψ π σ).probEvent (observation i s r) •
        ((exAnteLaw ψ π σ).conditionalOnOrSelf (observation i s r)).expect fun x ↦
          (G x.1).payoff i (Function.update x.2.2 i r) -
            (G x.1).payoff i (Function.update x.2.2 i b) := by
  rw [FinDist.probEvent_smul_expect_conditionalOnOrSelf, obedienceSlack]
  congr 1
  funext x
  split_ifs with hx
  · rw [show Function.update x.2.2 i r = x.2.2 by rw [← hx.2, Function.update_eq_self]]
  · rfl

/-- At a null observation every unilateral switch has zero weighted slack. -/
theorem obedienceSlack_eq_zero_of_observationMass_eq_zero (i : I) (s : T i) (r b : A i)
    (h : observationMass ψ π σ i s r = 0) : obedienceSlack G ψ π σ i s r b = 0 := by
  classical
  rw [obedienceSlack_eq_probEvent_smul, show (exAnteLaw ψ π σ).probEvent (observation i s r) = 0
    from h, zero_smul]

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

private lemma sum_expect {X K : Type*} [Fintype X] [Fintype K] (p : FinDist X)
    (f : K → X → ℝ) : ∑ k, p.expect (f k) = p.expect (fun x ↦ ∑ k, f k x) := by
  simp only [FinDist.expect_eq_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- On a positive observation, the local slack is the observation probability times the
conditional payoff from following `r` minus the conditional payoff from switching to `b`. This
measures the size of the incentive to obey, not only its sign. -/
theorem obedienceSlack_eq_observationMass_mul (i : I) (s : T i) (r b : A i)
    (h : 0 < observationMass ψ π σ i s r) :
    obedienceSlack G ψ π σ i s r b = observationMass ψ π σ i s r *
      (conditionalPayoff G ψ π σ i s r r h - conditionalPayoff G ψ π σ i s r b h) := by
  classical
  have hpos : 0 < (exAnteLaw ψ π σ).probEvent (observation i s r) := h
  rw [obedienceSlack_eq_probEvent_smul, ← FinDist.conditionalOn_eq_conditionalOnOrSelf _ _ hpos,
    FinDist.expect_sub, smul_eq_mul]
  rfl

/-- On a positive observation, following has at least the conditional payoff of switching to
`b` exactly when the weighted slack is nonnegative. -/
theorem obedienceSlack_nonneg_iff_conditionalPayoff_le (i : I) (s : T i) (r b : A i)
    (h : 0 < observationMass ψ π σ i s r) :
    0 ≤ obedienceSlack G ψ π σ i s r b ↔
      conditionalPayoff G ψ π σ i s r b h ≤ conditionalPayoff G ψ π σ i s r r h := by
  rw [obedienceSlack_eq_observationMass_mul, mul_nonneg_iff_of_pos_left h, sub_nonneg]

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
  simp only [responseGame, ← FinDist.expect_sub, realized]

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

/-! ### Optimal responses against followers -/

private lemma follow_sub_response_eq_sum (i : I) (d : T i → A i → A i) :
    (responseGame G ψ π σ).payoff i (fun _ _ r ↦ r) -
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d) =
      ∑ s, ∑ r, obedienceSlack G ψ π σ i s r (d s r) := by
  classical
  rw [follow_sub_response]
  simp only [obedienceSlack, observation, Set.mem_ofPred_eq, sum_expect, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Against opponents who follow, the payoff difference between two responses is the sum over
signals and recommendations of the reversed difference in weighted slacks. -/
theorem response_payoff_sub_eq_sum (i : I) (d e : T i → A i → A i) :
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d) -
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e) =
      ∑ s, ∑ r, (obedienceSlack G ψ π σ i s r (e s r) -
        obedienceSlack G ψ π σ i s r (d s r)) := by
  simp only [Finset.sum_sub_distrib, ← follow_sub_response_eq_sum, sub_sub_sub_cancel_left]

/-- Against opponents who follow, the largest ex-ante gain from replacing the response `d` is the
sum over signals and recommendations of the excess of its weighted slack over the least one.
The gain is attained by minimizing slack at each observation separately. -/
theorem isGreatest_response_payoff_sub (i : I) (d : T i → A i → A i) :
    IsGreatest (Set.range fun e ↦
        (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e) -
          (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d))
      (∑ s, ∑ r, (obedienceSlack G ψ π σ i s r (d s r) -
        ⨅ b, obedienceSlack G ψ π σ i s r b)) := by
  simp only [response_payoff_sub_eq_sum]
  constructor
  · have least (s : T i) (r : A i) :=
      haveI : Nonempty (A i) := ⟨r⟩
      exists_eq_ciInf_of_finite (f := obedienceSlack G ψ π σ i s r)
    choose e he using least
    exact ⟨e, by simp only [he]⟩
  · rintro _ ⟨e, rfl⟩
    exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦
      sub_le_sub_left (ciInf_le (Set.finite_range _).bddBelow _) _

/-- The observations of a player partition the ex-ante law. -/
theorem sum_observationMass (i : I) : ∑ s, ∑ r, observationMass ψ π σ i s r = 1 := by
  classical
  simp only [observationMass_eq_expect, sum_expect, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, FinDist.expect_const]

/-- If no switch gains more than `δ` in conditional payoff at any observation, then no response
gains more than `δ` ex ante over following. The hypothesis is weighted by the observation
probability, so it holds automatically at null observations. -/
theorem response_payoff_le_follow_add (i : I) {δ : ℝ}
    (h : ∀ s r b, -δ * observationMass ψ π σ i s r ≤ obedienceSlack G ψ π σ i s r b)
    (d : T i → A i → A i) :
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d) ≤
      (responseGame G ψ π σ).payoff i (fun _ _ r ↦ r) + δ := by
  have bound := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ h s r (d s r)
  simp only [← Finset.mul_sum, sum_observationMass, ← follow_sub_response_eq_sum] at bound
  linarith

open Classical in
private lemma response_payoff_sub_switch (i : I) (d : T i → A i → A i)
    (s : T i) (r b : A i) :
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ a ↦ a) i d) -
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ a ↦ a) i
        (fun t a ↦ if t = s ∧ a = r then b else d t a)) =
      obedienceSlack G ψ π σ i s r b - obedienceSlack G ψ π σ i s r (d s r) := by
  rw [response_payoff_sub_eq_sum, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · intro t _ ht
    simp [ht]
  · simp

/-- Against opponents who follow, a deterministic response maximizes ex-ante payoff exactly
when it minimizes the weighted obedience slack at each signal and recommendation. The rule
need not be obedient, and any action minimizes slack at a null observation. -/
theorem isMaxOn_response_payoff_iff (i : I) (d : T i → A i → A i) :
    IsMaxOn (fun e ↦ (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e))
      Set.univ d ↔
      ∀ s r b, obedienceSlack G ψ π σ i s r (d s r) ≤ obedienceSlack G ψ π σ i s r b := by
  rw [isMaxOn_univ_iff]
  constructor
  · intro h s r b
    rw [← sub_nonneg, ← response_payoff_sub_switch]
    exact sub_nonneg.mpr (h _)
  · intro h e
    rw [← sub_nonneg, response_payoff_sub_eq_sum]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (h s r _)

/-- Following is a strict Nash equilibrium of the response game exactly when every switch
to a different action has positive weighted slack. In particular, a null observation rules
out strictness for a player with more than one action, even if following is uniquely optimal
at every positive observation. -/
theorem isStrictNash_follow_iff :
    (responseGame G ψ π σ).IsStrictNash (fun _ _ r ↦ r) ↔
      ∀ i s r b, b ≠ r → 0 < obedienceSlack G ψ π σ i s r b := by
  classical
  have self (i : I) (s : T i) (r : A i) : obedienceSlack G ψ π σ i s r r = 0 := by
    rw [obedienceSlack_eq_probEvent_smul]
    simp [FinDist.expect_const]
  constructor
  · intro h i s r b hb
    have he := response_payoff_sub_switch G ψ π σ i (fun _ a ↦ a) s r b
    rw [Function.update_eq_self, self, sub_zero] at he
    rw [← he, sub_pos]
    apply h
    intro eq
    exact hb (by simpa using congrFun (congrFun eq s) r)
  · intro h i d hd
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hd
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hs
    have nonneg (t : T i) (a : A i) : 0 ≤ obedienceSlack G ψ π σ i t a (d t a) := by
      by_cases e : d t a = a
      · rw [e, self]
      · exact (h i t a _ e).le
    rw [← sub_pos, follow_sub_response_eq_sum]
    exact Finset.sum_pos' (fun t _ ↦ Finset.sum_nonneg fun a _ ↦ nonneg t a)
      ⟨s, Finset.mem_univ _, Finset.sum_pos' (fun a _ ↦ nonneg s a)
        ⟨r, Finset.mem_univ _, h i s r _ hr⟩⟩

end MathEconLib.GameTheory.BayesCorrelated
