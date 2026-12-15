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

The second half of the file makes everything explicit. Each conditional belief is two thirds on a
matching opponent; the lottery `lottery i r` (minus one on a match with the report, two otherwise)
has mean zero at the reported type and mean one at the other type; no misreport gains more than
three halves under the base mechanism that charges reported values; and with multiplier
`K = 3 / 2` the mechanism is Bayesian incentive compatible, leaves zero interim utility and
extracts the expected highest value. Threshold control: every `K < 1 / 3` breaks Bayesian
incentive compatibility, because a high bidder then gains by reporting low.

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

/-! ### Explicit lotteries and multiplier -/

/-- The one opponent of bidder `i`. -/
def other (i : Bool) : {j : Bool // j ≠ i} := ⟨!i, by cases i <;> decide⟩

/-- Each bidder has exactly one opponent. -/
instance (i : Bool) : Unique {j : Bool // j ≠ i} where
  default := other i
  uniq j := Subtype.ext (by obtain ⟨j, hj⟩ := j; cases i <;> cases j <;> simp_all [other])

/-- An opponent profile is the constant profile at the one opponent's type. -/
lemma opp_eq_const {i : Bool} (θo : OpponentProfile Θ i) : θo = fun _ ↦ θo (other i) := by
  funext j
  rw [Subsingleton.elim j (other i)]

/-- A sum over opponent profiles is a sum over the opponent's two types. -/
lemma sum_opponent {i : Bool} (g : OpponentProfile Θ i → ℝ) :
    ∑ θo, g θo = g (fun _ ↦ true) + g (fun _ ↦ false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique {j : Bool // j ≠ i} Bool) g (fun b ↦ g (fun _ ↦ b))
    fun θo ↦ congrArg g (opp_eq_const θo), Fintype.sum_bool]

/-- The prior mass of a profile with own type `s` and opponent type `b`. -/
lemma prior_insert_const (i s b : Bool) :
    prior (insert i s (fun _ ↦ b)) = if s = b then 1 / 3 else 1 / 6 := by
  change priorMass _ = _
  simp only [priorMass, insert_const_apply]
  cases i <;> cases s <;> cases b <;> norm_num

/-- Each own type has marginal probability one half. -/
lemma marginalD_prior (i s : Bool) : prior.marginalD i s = 1 / 2 := by
  rw [marginalD_eq_sum_insert, sum_opponent, prior_insert_const, prior_insert_const]
  cases s <;> norm_num

/-- A bidder believes with probability two thirds that the opponent shares its type. -/
lemma condBelief_prior_const (i s b : Bool) :
    condBelief prior i s (fun _ ↦ b) = if s = b then 2 / 3 else 1 / 3 := by
  rw [condBelief_apply_eq_div prior i s (by rw [marginalD_prior]; norm_num) (fun _ ↦ b),
    prior_insert_const,
    marginalD_prior]
  split_ifs <;> norm_num

/-- Conditional expectations in the example are two-term sums. -/
lemma expect_condBelief_prior (i t : Bool) (g : OpponentProfile Θ i → ℝ) :
    (condBelief prior i t).expect g =
      (if t = true then 2 / 3 else 1 / 3) * g (fun _ ↦ true) +
        (if t = false then 2 / 3 else 1 / 3) * g (fun _ ↦ false) := by
  rw [FinDist.expect_eq_sum, sum_opponent]
  simp only [smul_eq_mul, FinDist.pmf_eq_coe, condBelief_prior_const]

/-- Bidder `i`'s lottery for report `r`: minus one if the opponent's type matches the report and
two otherwise. `withLotteries` charges `K` times it, so a bidder receives `K` on a match and pays
`2 * K` otherwise. -/
def lottery (i r : Bool) (θo : OpponentProfile Θ i) : ℝ := if θo (other i) = r then -1 else 2

/-- The lottery has mean zero at the reported type and mean one at the other type, so the margin
`δ` is one. -/
theorem expect_lottery (i t r : Bool) :
    (condBelief prior i t).expect (lottery i r) = if t = r then 0 else 1 := by
  rw [expect_condBelief_prior]
  simp only [lottery]
  cases t <;> cases r <;> norm_num

/-- The efficient winner: bidder `false` wins only when its type is high and the other's is low. -/
def winner (θ : Profile Θ) : Bool := if θ false = true ∧ θ true = false then false else true

/-- The winner has the highest value at every profile. -/
theorem value_le_value_winner (θ : Profile Θ) (j : Bool) : value j θ ≤ value (winner θ) θ := by
  have e1 : θ (!false) = θ true := rfl
  have e2 : θ (!true) = θ false := rfl
  unfold winner value
  cases h1 : θ true <;> cases h2 : θ false <;> cases j <;> simp [e1, e2, h1, h2] <;> norm_num

/-- The single-object environment of the example. -/
abbrev env : QuasilinearEnvironment Bool Θ Bool := QuasilinearEnvironment.singleObject value

/-- The base mechanism gives the object to the winner and charges each bidder its reported value. -/
abbrev baseMechanism : DirectMechanism Bool Θ Bool := chargeReportedValue env winner

/-- No misreport gains more than three halves at any profile under the base mechanism. -/
theorem utility_baseMechanism_le (i s r : Bool) (θo : OpponentProfile Θ i) :
    env.utility baseMechanism i (insert i s θo) (insert i r θo) ≤
      env.utility baseMechanism i (insert i s θo) (insert i s θo) + 3 / 2 := by
  rw [utility_chargeReportedValue_self, zero_add, opp_eq_const θo]
  generalize θo (other i) = b
  simp only [QuasilinearEnvironment.utility, chargeReportedValue,
    QuasilinearEnvironment.singleObject, winner, value, insert_const_apply]
  cases i <;> cases s <;> cases r <;> cases b <;> norm_num

/-- The explicit mechanism: the base mechanism with the lotteries scaled by `K`. -/
abbrev lotteryMechanism (K : ℝ) : DirectMechanism Bool Θ Bool :=
  withLotteries baseMechanism K lottery

/-- Every lottery has mean zero at its own type. -/
theorem expect_lottery_self (i s : Bool) : (condBelief prior i s).expect (lottery i s) = 0 := by
  simp [expect_lottery]

/-- With `K = 3 / 2`, the bound `V / δ` for gain bound `V = 3 / 2` and margin `δ = 1`, the explicit
mechanism is Bayesian incentive compatible. -/
theorem isBIC_lotteryMechanism :
    IsBIC env (lotteryMechanism (3 / 2)) prior.toMeasure (finDistBeliefs prior) :=
  isBIC_withLotteries utility_baseMechanism_le expect_lottery_self fun i r s hsr ↦ by
    simp [expect_lottery, hsr]

/-- Every type of the explicit mechanism has zero interim utility. -/
theorem interimUtility_lotteryMechanism_self (K : ℝ) (i s : Bool) :
    interimUtility env (lotteryMechanism K) prior.toMeasure (finDistBeliefs prior) i s s = 0 := by
  rw [interimUtility_withLotteries_self expect_lottery_self, interimUtility_finDistBeliefs]
  simp only [utility_chargeReportedValue_self, FinDist.expect_const]

/-- The explicit mechanism's expected revenue is the expected highest value. -/
theorem expect_revenue_lotteryMechanism (K : ℝ) :
    prior.expect (lotteryMechanism K).revenue = prior.expect (fun θ ↦ value (winner θ) θ) := by
  rw [expect_revenue_withLotteries expect_lottery_self]
  exact congrArg prior.expect (funext fun θ ↦ (revenue_chargeReportedValue env winner θ).trans
    (QuasilinearEnvironment.totalValue_singleObject value θ (winner θ)))

/-- Threshold control: with any multiplier below one third, a high bidder `true` gains by reporting
low. Under the true belief the opponent is low with probability one third, and then the bidder
still wins and saves one; the lottery costs it `K`. So the explicit mechanism is not Bayesian
incentive compatible, and the multiplier cannot be dropped. -/
theorem not_isBIC_lotteryMechanism_of_lt {K : ℝ} (hK : K < 1 / 3) :
    ¬ IsBIC env (lotteryMechanism K) prior.toMeasure (finDistBeliefs prior) := by
  intro h
  have hbic := h.bic true true (Set.mem_univ _) false (Set.mem_univ _)
  rw [interimUtility_lotteryMechanism_self, interimUtility_withLotteries,
    interimUtility_finDistBeliefs, expect_lottery, expect_condBelief_prior] at hbic
  simp only [QuasilinearEnvironment.utility, chargeReportedValue,
    QuasilinearEnvironment.singleObject, winner, value, insert_const_apply] at hbic
  norm_num at hbic
  linarith

end MathEconLib.Examples.Mechanism.FullSurplusExtraction
