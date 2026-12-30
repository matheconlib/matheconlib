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

/-! ### The smallest positive loss against followers

The margin is over strictly positive excesses, not over deviations from following.
It can therefore exist in the presence of ties and null observations, even for a
nonobedient decision rule. Suggested by Svyable in the review of #1973.
-/

/-- Weighted loss from choosing action `b` instead of a best action at observation `(s,r)`. -/
def slackExcess (i : I) (s : T i) (r b : A i) : ℝ :=
  obedienceSlack G ψ π σ i s r b - ⨅ a, obedienceSlack G ψ π σ i s r a

/-- A local best action incurs no excess; other actions cannot do better. -/
theorem slackExcess_nonneg (i : I) (s : T i) (r b : A i) :
    0 ≤ slackExcess G ψ π σ i s r b :=
  sub_nonneg.mpr (ciInf_le (Set.finite_range _).bddBelow _)

/-- Every choice at a null observation has zero excess, so none uses the loss budget. -/
theorem slackExcess_eq_zero_of_observationMass_eq_zero (i : I) (s : T i) (r b : A i)
    (h : observationMass ψ π σ i s r = 0) : slackExcess G ψ π σ i s r b = 0 := by
  have : Nonempty (A i) := ⟨r⟩
  have hz (a : A i) := obedienceSlack_eq_zero_of_observationMass_eq_zero G ψ π σ i s r a h
  simp only [slackExcess, hz, ciInf_const, sub_self]

/-- The best ex-ante gain available by replacing `d`, against opponents who follow. -/
def responseLoss (i : I) (d : T i → A i → A i) : ℝ :=
  ⨆ e : T i → A i → A i,
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e) -
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d)

private lemma exists_zero_excess (i : I) :
    ∃ e : T i → A i → A i, ∀ s r, slackExcess G ψ π σ i s r (e s r) = 0 := by
  have least (s : T i) (r : A i) :=
    haveI : Nonempty (A i) := ⟨r⟩
    exists_eq_ciInf_of_finite (f := obedienceSlack G ψ π σ i s r)
  choose e he using least
  exact ⟨e, fun s r ↦ sub_eq_zero.mpr (he s r)⟩

private lemma responseLoss_sum (i : I) (d : T i → A i → A i) :
    responseLoss G ψ π σ i d =
      ∑ x : T i × A i, slackExcess G ψ π σ i x.1 x.2 (d x.1 x.2) := by
  classical
  let u (e : T i → A i → A i) :=
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e)
  let total (e : T i → A i → A i) :=
    ∑ x : T i × A i, slackExcess G ψ π σ i x.1 x.2 (e x.1 x.2)
  have eq (e : T i → A i → A i) :
      (responseGame G ψ π σ).payoff i (fun _ _ r ↦ r) - u e =
        ∑ s, ∑ r, obedienceSlack G ψ π σ i s r (e s r) := by
    unfold u
    rw [follow_sub_response]
    simp only [obedienceSlack, observation, Set.mem_ofPred_eq, sum_expect, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have diff (e : T i → A i → A i) : u e - u d = total d - total e := by
    simp only [total, Fintype.sum_prod_type, slackExcess, Finset.sum_sub_distrib,
      sub_sub_sub_cancel_right, ← eq, sub_sub_sub_cancel_left]
  change sSup (Set.range fun e ↦ u e - u d) = total d
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨e, he⟩ := exists_zero_excess G ψ π σ i
    exact ⟨e, by change u e - u d = total d; rw [diff]; simp [total, he]⟩
  · rintro _ ⟨e, rfl⟩
    change u e - u d ≤ total d
    rw [diff]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ slackExcess_nonneg G ψ π σ i _ _ _)

/-- Without any positive local excess every deterministic response is optimal. -/
theorem isMaxOn_response_of_no_positive_excess (i : I)
    (h : ¬ ∃ s r b, 0 < slackExcess G ψ π σ i s r b) (d : T i → A i → A i) :
    IsMaxOn (fun e ↦ (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i e))
      Set.univ d := by
  classical
  rw [isMaxOn_univ_iff]
  intro e
  apply sub_nonpos.mp
  suffices responseLoss G ψ π σ i d ≤ 0 from
    (le_ciSup (f := fun a : T i → A i → A i ↦
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i a) -
      (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d))
      (Set.finite_range _).bddAbove e).trans this
  rw [responseLoss_sum]
  exact Finset.sum_nonpos fun x _ ↦ not_lt.mp fun hx ↦ h ⟨x.1, x.2, _, hx⟩

/-- The smallest positive local excess is exactly the smallest positive ex-ante loss.
It is attained by changing a pointwise best response at just one observation. -/
theorem exists_least_positive_responseLoss (i : I)
    (h : ∃ s r b, 0 < slackExcess G ψ π σ i s r b) :
    ∃ γ : ℝ, IsLeast {x | 0 < x ∧ ∃ s r b, slackExcess G ψ π σ i s r b = x} γ ∧
      IsLeast {x | 0 < x ∧ ∃ d, responseLoss G ψ π σ i d = x} γ := by
  classical
  let g (x : T i × A i × A i) := slackExcess G ψ π σ i x.1 x.2.1 x.2.2
  let pos := Finset.univ.filter fun x ↦ 0 < g x
  have hn : pos.Nonempty := by
    obtain ⟨s, r, b, hb⟩ := h
    exact ⟨(s, r, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  obtain ⟨⟨s, r, b⟩, hm, hmin⟩ := pos.exists_min_image g hn
  have hp := (Finset.mem_filter.mp hm).2
  have least : IsLeast {x | 0 < x ∧ ∃ t a c, slackExcess G ψ π σ i t a c = x}
      (g (s, r, b)) := by
    refine ⟨⟨hp, s, r, b, rfl⟩, ?_⟩
    rintro _ ⟨hx, t, a, c, rfl⟩
    exact hmin (t, a, c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨_, least, ⟨hp, ?_⟩, ?_⟩
  · obtain ⟨e, he⟩ := exists_zero_excess G ψ π σ i
    refine ⟨fun t a ↦ if (t, a) = (s, r) then b else e t a, ?_⟩
    rw [responseLoss_sum, Finset.sum_eq_single (s, r)]
    · simp [g]
    · rintro ⟨t, a⟩ _ hne
      simp only [ite_eq_right hne, he]
    · simp
  · rintro _ ⟨hx, d, rfl⟩
    rw [responseLoss_sum] at hx ⊢
    obtain ⟨x, hx', hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
    have nn (y : T i × A i) (_ : y ∈ Finset.univ) :
        0 ≤ slackExcess G ψ π σ i y.1 y.2 (d y.1 y.2) :=
      slackExcess_nonneg G ψ π σ i _ _ _
    exact le_trans (least.2 ⟨lt_of_le_of_ne (nn x hx') (Ne.symm hnz), x.1, x.2, _, rfl⟩)
      (Finset.single_le_sum nn hx')

/-- With positive local margin `γ`, a response within `ε` of optimality can make at most
`⌊ε / γ⌋₊` strictly suboptimal observation choices. Tied best actions do not count. -/
theorem card_suboptimal_le_floor (i : I) (d : T i → A i → A i) {γ ε : ℝ}
    (hγ : IsLeast {x | 0 < x ∧ ∃ s r b, slackExcess G ψ π σ i s r b = x} γ)
    (hε : responseLoss G ψ π σ i d ≤ ε) :
    (Finset.univ.filter fun x : T i × A i ↦
      0 < slackExcess G ψ π σ i x.1 x.2 (d x.1 x.2)).card ≤ ⌊ε / γ⌋₊ := by
  let f (x : T i × A i) := slackExcess G ψ π σ i x.1 x.2 (d x.1 x.2)
  let bad := Finset.univ.filter fun x ↦ 0 < f x
  apply Nat.le_floor
  apply (le_div_iff₀ hγ.1.1).mpr
  rw [responseLoss_sum] at hε
  calc
    (bad.card : ℝ) * γ = ∑ _x ∈ bad, γ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, f x := Finset.sum_le_sum fun x hx ↦
      hγ.2 ⟨(Finset.mem_filter.mp hx).2, x.1, x.2, _, rfl⟩
    _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ slackExcess_nonneg G ψ π σ i _ _ _
    _ ≤ ε := hε

/-- Observations where a deterministic response makes a strictly suboptimal choice. -/
def responseMistakes (i : I) (d : T i → A i → A i) : Finset (T i × A i) :=
  Finset.univ.filter fun x ↦ 0 < slackExcess G ψ π σ i x.1 x.2 (d x.1 x.2)

/-- Only observations with a strictly suboptimal action can contribute a mistake.
In particular, null observations and all-optimal rows are excluded. -/
def lossObservations (i : I) : Finset (T i × A i) :=
  Finset.univ.filter fun x ↦ ∃ b, 0 < slackExcess G ψ π σ i x.1 x.2 b

/-- The least positive local excess, used only on `lossObservations`. -/
def localLossGap (i : I) (x : T i × A i) : ℝ :=
  sInf {z | 0 < z ∧ ∃ b, slackExcess G ψ π σ i x.1 x.2 b = z}

/-- Each eligible observation has an attained positive gap, even with tied best actions. -/
theorem isLeast_localLossGap (i : I) {x : T i × A i}
    (hx : x ∈ lossObservations G ψ π σ i) :
    IsLeast {z | 0 < z ∧ ∃ b, slackExcess G ψ π σ i x.1 x.2 b = z}
      (localLossGap G ψ π σ i x) := by
  let f := slackExcess G ψ π σ i x.1 x.2
  let actions := Finset.univ.filter fun b ↦ 0 < f b
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨a, ha, hmin⟩ := actions.exists_min_image f
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have least : IsLeast {z | 0 < z ∧ ∃ c, f c = z} (f a) := by
    refine ⟨⟨(Finset.mem_filter.mp ha).2, a, rfl⟩, ?_⟩
    rintro _ ⟨hz, c, rfl⟩
    exact hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  unfold localLossGap
  exact least.csInf_eq.symm ▸ least

private lemma responseMistakes_bound (i : I) (d : T i → A i → A i) :
    responseMistakes G ψ π σ i d ⊆ lossObservations G ψ π σ i ∧
    ∑ x ∈ responseMistakes G ψ π σ i d, localLossGap G ψ π σ i x ≤
      responseLoss G ψ π σ i d := by
  have sub : responseMistakes G ψ π σ i d ⊆ lossObservations G ψ π σ i := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, (Finset.mem_filter.mp hx).2⟩
  refine ⟨sub, ?_⟩
  rw [responseLoss_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (responseMistakes G ψ π σ i d))
    fun _ _ _ ↦ slackExcess_nonneg G ψ π σ i _ _ _)
  exact Finset.sum_le_sum fun x hx ↦ (isLeast_localLossGap G ψ π σ i (sub hx)).2
    ⟨(Finset.mem_filter.mp hx).2, _, rfl⟩

/-- A prescribed set of mistakes can be realized at exactly the sum of its local gaps. -/
theorem exists_responseLoss_eq_sum_localLossGap (i : I) {S : Finset (T i × A i)}
    (hS : S ⊆ lossObservations G ψ π σ i) :
    ∃ d, responseMistakes G ψ π σ i d = S ∧
      responseLoss G ψ π σ i d = ∑ x ∈ S, localLossGap G ψ π σ i x := by
  classical
  obtain ⟨e, he⟩ := exists_zero_excess G ψ π σ i
  have realize (x : T i × A i) : ∃ b, slackExcess G ψ π σ i x.1 x.2 b =
      if x ∈ S then localLossGap G ψ π σ i x else 0 := by
    split
    · next hx => exact (isLeast_localLossGap G ψ π σ i (hS hx)).1.2
    · exact ⟨_, he _ _⟩
  choose a ha using realize
  refine ⟨fun s r ↦ a (s, r), ?_, ?_⟩
  · ext x
    rw [responseMistakes, Finset.mem_filter, and_iff_right (Finset.mem_univ _), ha]
    by_cases hx : x ∈ S
    · simp [hx, (isLeast_localLossGap G ψ π σ i (hS hx)).1.1]
    · simp [hx]
  · rw [responseLoss_sum]
    exact (Finset.sum_congr rfl fun x _ ↦ ha x).trans (by rw [← Finset.sum_filter]; simp)

/-- A loss budget permits at least `k` mistakes precisely when it covers the gaps
of some `k` eligible observations. In that case exactly `k` mistakes suffice. -/
theorem responseLoss_budget_iff (i : I) (k : ℕ) (ε : ℝ) :
    (∃ d, k ≤ (responseMistakes G ψ π σ i d).card ∧ responseLoss G ψ π σ i d ≤ ε) ↔
      ∃ S ∈ (lossObservations G ψ π σ i).powersetCard k,
        ∑ x ∈ S, localLossGap G ψ π σ i x ≤ ε := by
  constructor
  · rintro ⟨d, hd, hε⟩
    obtain ⟨sub, bound⟩ := responseMistakes_bound G ψ π σ i d
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hd
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hS.trans sub, hc⟩, ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS fun x hx _ ↦
      (isLeast_localLossGap G ψ π σ i (sub hx)).1.1.le).trans (bound.trans hε)
  · rintro ⟨S, hS, hε⟩
    obtain ⟨sub, hc⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨d, hd, he⟩ := exists_responseLoss_eq_sum_localLossGap G ψ π σ i sub
    exact ⟨d, by rw [hd, hc], he.trans_le hε⟩

/-- Choose the `k` smallest gaps without fixing a tie-breaking order. The pairwise
comparison certifies a sorted prefix, and its sum is the attained minimum loss
for exactly `k` mistakes and the sharp threshold for at least `k` mistakes. -/
theorem isLeast_responseLoss_card (i : I) {k : ℕ}
    (hk : k ≤ (lossObservations G ψ π σ i).card) :
    ∃ S ∈ (lossObservations G ψ π σ i).powersetCard k,
      (∀ x ∈ S, ∀ y ∈ lossObservations G ψ π σ i, y ∉ S →
        localLossGap G ψ π σ i x ≤ localLossGap G ψ π σ i y) ∧
      IsLeast {z | ∃ d, (responseMistakes G ψ π σ i d).card = k ∧
        responseLoss G ψ π σ i d = z} (∑ x ∈ S, localLossGap G ψ π σ i x) ∧
      ∀ ε, (∃ d, k ≤ (responseMistakes G ψ π σ i d).card ∧
        responseLoss G ψ π σ i d ≤ ε) ↔ ∑ x ∈ S, localLossGap G ψ π σ i x ≤ ε := by
  classical
  let g := localLossGap G ψ π σ i
  let E := lossObservations G ψ π σ i
  obtain ⟨S, hS, least⟩ := (E.powersetCard k).exists_min_image
    (fun U ↦ ∑ x ∈ U, g x) (Finset.powersetCard_nonempty.mpr hk)
  obtain ⟨sub, hc⟩ := Finset.mem_powersetCard.mp hS
  have budget (ε : ℝ) : (∃ d, k ≤ (responseMistakes G ψ π σ i d).card ∧
      responseLoss G ψ π σ i d ≤ ε) ↔ ∑ x ∈ S, g x ≤ ε := by
    rw [responseLoss_budget_iff]
    exact ⟨fun ⟨U, hU, hu⟩ ↦ (least U hU).trans hu, fun h ↦ ⟨S, hS, h⟩⟩
  refine ⟨S, hS, ?_, ?_, budget⟩
  · intro x hx y hy hny
    have hn : y ∉ S.erase x := fun h ↦ hny (Finset.mem_of_mem_erase h)
    have swap : insert y (S.erase x) ∈ E.powersetCard k := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hy
        ((Finset.erase_subset x S).trans sub), ?_⟩
      rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hx, hc]
    have h := least _ swap
    rw [Finset.sum_insert hn, ← Finset.add_sum_erase S g hx] at h
    exact le_of_add_le_add_right h
  · obtain ⟨d, hd, he⟩ := exists_responseLoss_eq_sum_localLossGap G ψ π σ i sub
    refine ⟨⟨d, by rw [hd, hc], he⟩, ?_⟩
    rintro _ ⟨e, hcard, rfl⟩
    exact (budget _).mp ⟨e, hcard.ge, le_rfl⟩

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
