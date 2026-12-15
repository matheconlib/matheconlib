/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.FiniteBeliefs
public import MathEconLib.Mechanism.ExpectedExternality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum

/-!
# AGV in finite bilateral trade, and boundary cases

A buyer with value `0` or `2` and a seller with cost `1` or `3` have independent uniform types.
Trade is efficient only at buyer value `2` and seller cost `1`. The AGV mechanism is efficient,
Bayesian incentive compatible and budget balanced. The low buyer type gets interim utility `-1/2`
and the high-cost seller type `1/4`. These AGV transfers therefore fail interim individual
rationality, and no constant payment from the seller to the buyer repairs both types: the buyer
needs at least `1/2` and the seller can give at most `1/4`.

A separate environment, not the bilateral trade, has perfectly correlated types and its own values
and efficient rule. There AGV transfers built from the unconditional opponent marginals admit a
profitable misreport under the correlated beliefs, so they are not Bayesian incentive compatible
and independence cannot be dropped. With one agent every AGV transfer is zero. The outcome space
needs no finiteness.

The numbers follow the design discussion in matheconlib issue #454.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Mechanism.ExpectedExternality

open MeasureTheory ProbabilityTheory MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.GameTheory.BayesianPrior MathEconLib.Probability
open scoped ENNReal

/-! ### Binary profiles -/

/-- Opponents of agent `i` share the binary type `t`. -/
def opponents (i : Bool) (t : Bool) : OpponentProfile (fun _ : Bool ↦ Bool) i := fun _ ↦ t

/-- Every opponent has the shared type. -/
@[simp] lemma opponents_apply (i t : Bool) (j : {j : Bool // j ≠ i}) : opponents i t j = t := rfl

/-- Inserting an own type into constant opponents gives an explicit profile. -/
@[simp] lemma insert_opponents (i r t : Bool) :
    insert i r (opponents i t) = fun j ↦ if j = i then r else t := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj, opponents]

/-- With two agents, the opponent sum has the single term `!i`. -/
lemma sum_opponentIndex (i : Bool) (F : {j : Bool // j ≠ i} → ℝ) :
    ∑ j, F j = F ⟨!i, by cases i <;> decide⟩ := by
  refine Fintype.sum_eq_single _ fun j hj ↦ absurd (Subtype.ext ?_) hj
  obtain ⟨j, hji⟩ := j
  cases i <;> cases j <;> simp_all

/-- Agent `false` has the single opponent `true`. -/
lemma sum_opponentIndex_false (F : {j : Bool // j ≠ false} → ℝ) :
    ∑ j, F j = F ⟨true, by decide⟩ :=
  sum_opponentIndex false F

/-- Agent `true` has the single opponent `false`. -/
lemma sum_opponentIndex_true (F : {j : Bool // j ≠ true} → ℝ) :
    ∑ j, F j = F ⟨false, by decide⟩ :=
  sum_opponentIndex true F

/-- With two agents, the welfare of the others is the value of agent `!i`. -/
lemma welfareExcl_bool {O : Type*} (E : QuasilinearEnvironment Bool (fun _ : Bool ↦ Bool) O)
    (i : Bool) (θ : Bool → Bool) (o : O) : E.welfareExcl i θ o = E.value (!i) θ o := by
  have : Finset.univ.erase i = {!i} := by cases i <;> decide
  rw [QuasilinearEnvironment.welfareExcl_eq_sum_erase, this, Finset.sum_singleton]

/-! ### Finite bilateral trade -/

/-- Each type is equally likely. -/
def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- The equal mixture of two points has total mass one. -/
instance : IsProbabilityMeasure coin := ⟨by
  norm_num [coin]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Integrating against the fair coin averages the two values. -/
lemma integral_coin (H : Bool → ℝ) : ∫ x, H x ∂coin = (H false + H true) / 2 := by
  have hint (b : Bool) : Integrable H ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    Integrable.of_finite.smul_measure (by norm_num)
  rw [coin, integral_add_measure (hint false) (hint true), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

/-- Buyer (`false`) and seller (`true`) types are independent fair coins. -/
def tradePrior : Measure (Bool → Bool) := Measure.pi fun _ ↦ coin

instance : IsProbabilityMeasure tradePrior := by
  unfold tradePrior
  infer_instance

/-- The product prior makes each type independent of the other. -/
theorem isIndependentOfOpponents_tradePrior : IsIndependentOfOpponents tradePrior :=
  isIndependentOfOpponents_pi _

/-- Expectations over the other agent's type average its two values. -/
lemma integral_map_drop_tradePrior (i : Bool)
    (G : OpponentProfile (fun _ : Bool ↦ Bool) i → ℝ) :
    ∫ θo, G θo ∂(tradePrior.map (drop i)) =
      (G (opponents i false) + G (opponents i true)) / 2 := by
  rw [integral_map (measurable_drop i).aemeasurable
    (measurable_of_countable G).aestronglyMeasurable]
  have hdrop (θ : Bool → Bool) : G (drop i θ) = G (opponents i (θ (!i))) := by
    congr 1
    funext j
    obtain ⟨j, hj⟩ := j
    cases i <;> cases j <;> simp_all [drop, opponents]
  simp_rw [hdrop]
  rw [tradePrior, integral_comp_eval (μ := fun _ ↦ coin) (i := !i)
    (f := fun x ↦ G (opponents i x)) (measurable_of_countable _).aestronglyMeasurable,
    integral_coin]

/-- The buyer of type `t` values trade at `0` or `2`; the seller of type `t` has cost `1` or
`3`. No trade is worth `0` to both. -/
def tradeValue (i t trade : Bool) : ℝ :=
  if trade then (if i then -(if t then 3 else 1) else (if t then 2 else 0)) else 0

/-- Private quasilinear values for bilateral trade. -/
def tradeEnvironment : QuasilinearEnvironment Bool (fun _ : Bool ↦ Bool) Bool :=
  .ofPrivate tradeValue

/-- Values depend only on each agent's own type. -/
theorem isPrivateValues_tradeEnvironment : tradeEnvironment.IsPrivateValues :=
  QuasilinearEnvironment.isPrivateValues_ofPrivate _

/-- Trade exactly when the buyer has value `2` and the seller has cost `1`. -/
def efficientTrade (θ : Bool → Bool) : Bool := θ false && !θ true

/-- The AGV mechanism for bilateral trade. -/
def tradeAGV : DirectMechanism Bool (fun _ : Bool ↦ Bool) Bool :=
  agv tradeEnvironment tradePrior efficientTrade

/-- Trading exactly when the buyer values the good above the seller's cost is efficient. -/
theorem isTotalValueMaximizingOn_tradeAGV :
    IsTotalValueMaximizingOn tradeEnvironment tradeAGV Set.univ := by
  rw [isTotalValueMaximizingOn_iff]
  intro θ
  refine ⟨trivial, fun o _ ↦ ?_⟩
  change tradeEnvironment.totalValue θ o ≤ tradeEnvironment.totalValue θ (efficientTrade θ)
  cases hb : θ false <;> cases hs : θ true <;> cases o <;>
    norm_num [tradeEnvironment, tradeValue, efficientTrade, hb, hs]

/-- AGV is efficient, Bayesian incentive compatible and budget balanced in bilateral trade. -/
theorem tradeAGV_theorem :
    IsTotalValueMaximizingOn tradeEnvironment tradeAGV Set.univ ∧
      IsBIC tradeEnvironment tradeAGV tradePrior
        (independentBeliefs isIndependentOfOpponents_tradePrior) ∧
      Mechanism.IsBudgetBalanced tradeAGV :=
  agv_theorem _ _ _ isIndependentOfOpponents_tradePrior isPrivateValues_tradeEnvironment _
    isTotalValueMaximizingOn_tradeAGV

/-- The buyer's expected externality is the seller's expected value: `0` after reporting value
`0` and `-1/2` after reporting value `2`. -/
theorem expectedExternality_buyer (t : Bool) :
    expectedExternality tradeEnvironment tradePrior efficientTrade false t =
      if t then -1 / 2 else 0 := by
  rw [expectedExternality, integral_map_drop_tradePrior]
  cases t <;> norm_num [welfareExcl_bool, tradeEnvironment, tradeValue, efficientTrade]

/-- The seller's expected externality is the buyer's expected value: `1` after reporting cost
`1` and `0` after reporting cost `3`. -/
theorem expectedExternality_seller (t : Bool) :
    expectedExternality tradeEnvironment tradePrior efficientTrade true t =
      if t then 0 else 1 := by
  rw [expectedExternality, integral_map_drop_tradePrior]
  cases t <;> norm_num [welfareExcl_bool, tradeEnvironment, tradeValue, efficientTrade]

/-- Truthful interim utility of agent `i` with type `t`. -/
def tradeInterimUtility (i t : Bool) : ℝ :=
  interimUtility tradeEnvironment tradeAGV tradePrior
    (independentBeliefs isIndependentOfOpponents_tradePrior) i t t

/-- Interim utilities are `-1/2` and `0` for buyer values `0` and `2`, and `3/4` and `1/4` for
seller costs `1` and `3`. -/
theorem tradeInterimUtility_eq (i t : Bool) :
    tradeInterimUtility i t =
      if i then (if t then 1 / 4 else 3 / 4) else (if t then 0 else -1 / 2) := by
  rw [tradeInterimUtility, tradeAGV, agv_eq_expectedGroves,
    interimUtility_expectedGroves _ _ _ _ isPrivateValues_tradeEnvironment,
    integral_map_drop_tradePrior, integral_map_drop_tradePrior]
  cases i <;> cases t <;>
    simp only [agvRebate, sum_opponentIndex_false, sum_opponentIndex_true, Fintype.card_bool,
      opponents_apply, expectedExternality_buyer, expectedExternality_seller] <;>
    norm_num [tradeEnvironment, tradeValue, efficientTrade]

/-- The low-value buyer fails interim individual rationality under AGV. -/
theorem tradeInterimUtility_buyer_low_neg : tradeInterimUtility false false < 0 := by
  rw [tradeInterimUtility_eq]
  norm_num

/-- No constant payment `x` from seller to buyer makes both the low-value buyer and the high-cost
seller interim individually rational under the AGV transfers. -/
theorem not_exists_constant_reallocation_interimIR :
    ¬ ∃ x : ℝ, 0 ≤ tradeInterimUtility false false + x ∧
      0 ≤ tradeInterimUtility true true - x := by
  rintro ⟨x, hb, hs⟩
  rw [tradeInterimUtility_eq] at hb hs
  norm_num at hb hs
  linarith

/-! ### Correlated types -/

/-- The finite prior that assigns equal weight to the two constant profiles. -/
def correlatedFinDist : FinDist (Bool → Bool) :=
  FinDist.finMixture (FinDist.uniform (α := Bool)) (fun t ↦ FinDist.pure fun _ ↦ t)

/-- Both agents have type `false` or both have type `true`, each with probability one half. -/
def correlatedPrior : Measure (Bool → Bool) := correlatedFinDist.toMeasure

instance : IsProbabilityMeasure correlatedPrior :=
  inferInstanceAs (IsProbabilityMeasure correlatedFinDist.toMeasure)

private lemma correlatedPrior_eq :
    correlatedPrior = (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ false) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ true) := by
  ext s hs
  rw [correlatedPrior, correlatedFinDist, FinDist.toMeasure, FinDist.toPMF_finMixture,
    PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype, Fintype.sum_bool]
  simp only [FinDist.toPMF_pure, PMF.toMeasure_pure, add_apply, smul_apply, smul_eq_mul]
  change ENNReal.ofReal ((Fintype.card Bool : ℝ)⁻¹) * _ +
      ENNReal.ofReal ((Fintype.card Bool : ℝ)⁻¹) * _ = _
  have hweight : ENNReal.ofReal ((Fintype.card Bool : ℝ)⁻¹) = (1 / 2 : ℝ≥0∞) := by
    rw [Fintype.card_bool]
    change ENNReal.ofReal (2 : ℝ)⁻¹ = _
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, one_div]
  rw [hweight, add_comm]

/-- Each agent's conditional beliefs are obtained by conditioning the diagonal finite prior. -/
def correlatedBeliefs : ConditionalBeliefs correlatedPrior := finDistBeliefs correlatedFinDist

private lemma correlatedFinDist_marginalD (i s : Bool) :
    correlatedFinDist.marginalD i s = 1 / 2 := by
  have h := marginalType_toMeasure_singleton correlatedFinDist i s
  change marginalType correlatedPrior i {s} = _ at h
  have half : marginalType correlatedPrior i {s} = 1 / 2 := by
    simp only [marginalType, correlatedPrior_eq, Measure.map_add _ _ (measurable_pi_apply i),
      Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      Measure.map_dirac' (measurable_pi_apply i), add_apply, smul_apply, smul_eq_mul]
    cases s <;> simp
  rw [half] at h
  simpa [ENNReal.toReal_ofReal (correlatedFinDist.marginalD_nonneg i s)] using
    (congrArg ENNReal.toReal h).symm

private lemma correlatedBeliefs_opponents (i s : Bool) :
    correlatedBeliefs.opponents i s = Measure.dirac (opponents i s) := by
  apply Measure.ext_of_singleton
  intro θo
  have hs : 0 < correlatedFinDist.marginalD i s := by rw [correlatedFinDist_marginalD]; norm_num
  rw [correlatedBeliefs, finDistBeliefs_opponents_apply_of_pos _ _ _ hs,
    correlatedFinDist.condProbD_eq_of_pos i s (insert_self i s θo) hs, correlatedFinDist_marginalD]
  have hinsert (t : Bool) : (fun _ : Bool ↦ t) = insert i s θo ↔ t = s ∧ θo = opponents i t := by
    constructor
    · intro h
      refine ⟨(congrFun h i).trans (insert_self i s θo), ?_⟩
      calc
        θo = drop i (insert i s θo) := (drop_insert _ _ _).symm
        _ = opponents i t := congrArg (drop i) h.symm
    · rintro ⟨rfl, rfl⟩
      exact (insert_drop i fun _ : Bool ↦ t).symm
  change ENNReal.ofReal (correlatedFinDist.pmf (insert i s θo) / _) = _
  simp only [correlatedFinDist, FinDist.finMixture_pmf, Fintype.sum_bool, FinDist.uniform_pmf,
    Fintype.card_bool, Nat.cast_ofNat, FinDist.pure_pmf, hinsert]
  cases s
  · by_cases h : θo = opponents i false <;> norm_num [h, Measure.dirac_apply', eq_comm]
  · by_cases h : θo = opponents i true <;> norm_num [h, Measure.dirac_apply', eq_comm]

/-- Outcome `true` is worth `-2` or `0` to agent `false` and `5` or `1` to agent `true`, at types
`false` and `true`. Outcome `false` is worth `0` to both. -/
def correlatedValue (i t o : Bool) : ℝ :=
  if o then (if i then (if t then 1 else 5) else (if t then 0 else -2)) else 0

/-- Private values for the correlated example. -/
def correlatedEnvironment : QuasilinearEnvironment Bool (fun _ : Bool ↦ Bool) Bool :=
  .ofPrivate correlatedValue

/-- Choose outcome `false` only at the profile where agent `false` has type `false` and agent
`true` has type `true`. -/
def correlatedRule (θ : Bool → Bool) : Bool := θ false || !θ true

/-- The rule maximizes total value at every profile. -/
theorem isTotalValueMaximizingOn_correlated :
    IsTotalValueMaximizingOn correlatedEnvironment
      (agv correlatedEnvironment correlatedPrior correlatedRule) Set.univ := by
  rw [isTotalValueMaximizingOn_iff]
  intro θ
  refine ⟨trivial, fun o _ ↦ ?_⟩
  change correlatedEnvironment.totalValue θ o ≤
    correlatedEnvironment.totalValue θ (correlatedRule θ)
  cases h0 : θ false <;> cases h1 : θ true <;> cases o <;>
    norm_num [correlatedEnvironment, correlatedValue, correlatedRule, h0, h1]

/-- Expectations over the unconditional opponent law average the two constant profiles. -/
lemma integral_map_drop_correlatedPrior (i : Bool)
    (G : OpponentProfile (fun _ : Bool ↦ Bool) i → ℝ) :
    ∫ θo, G θo ∂(correlatedPrior.map (drop i)) =
      (G (opponents i false) + G (opponents i true)) / 2 := by
  simp only [correlatedPrior_eq, Measure.map_add _ _ (measurable_drop i),
    Measure.map_smul _ (measurable_drop i).aemeasurable, Measure.map_dirac' (measurable_drop i)]
  have hint (t : Bool) :
      Integrable G ((1 / 2 : ℝ≥0∞) • Measure.dirac (drop i fun _ : Bool ↦ t)) :=
    Integrable.of_finite.smul_measure (by norm_num)
  rw [integral_add_measure (hint false) (hint true), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring_nf
  rfl

/-- Built from the unconditional opponent law, agent `false`'s expected externality is `5/2`
after reporting `false` and `3` after reporting `true`. -/
theorem expectedExternality_correlated (t : Bool) :
    expectedExternality correlatedEnvironment correlatedPrior correlatedRule false t =
      if t then 3 else 5 / 2 := by
  rw [expectedExternality, integral_map_drop_correlatedPrior]
  cases t <;> norm_num [welfareExcl_bool, correlatedEnvironment, correlatedValue, correlatedRule]

/-- Agent `false` of type `false` believes the other agent also has type `false`, where the
outcome is `true` under either report. Reporting `true` raises its expected externality from `5/2`
to `3`, so its interim utility rises by `1/2`. -/
theorem interimUtility_correlated_misreport :
    interimUtility correlatedEnvironment
        (agv correlatedEnvironment correlatedPrior correlatedRule)
        correlatedPrior correlatedBeliefs false false true =
      interimUtility correlatedEnvironment
        (agv correlatedEnvironment correlatedPrior correlatedRule)
        correlatedPrior correlatedBeliefs false false false + 1 / 2 := by
  simp only [interimUtility_eq_integral, correlatedBeliefs_opponents]
  rw [integral_dirac, integral_dirac]
  simp only [QuasilinearEnvironment.utility_eq_value_add_transfer, update_insert]
  simp only [agv]
  have herase : Finset.univ.erase false = {true} := by decide
  simp only [balancedTransfer, herase, Finset.sum_singleton, insert_opponents,
    expectedExternality_correlated]
  norm_num [correlatedEnvironment, correlatedValue, correlatedRule]
  ring

/-- Without independence, the AGV transfers computed from the unconditional opponent law are not
Bayesian incentive compatible with respect to the correlated conditional beliefs. -/
theorem not_isBIC_agv_correlated :
    ¬ IsBIC correlatedEnvironment (agv correlatedEnvironment correlatedPrior correlatedRule)
      correlatedPrior correlatedBeliefs := by
  intro h
  have := h.bic false false trivial true trivial
  rw [interimUtility_correlated_misreport] at this
  linarith

/-! ### One agent -/

section OneAgent

variable {T : Unit → Type*} [∀ i, Finite (T i)] [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] {O : Type*}
  (E : QuasilinearEnvironment Unit T O) (ν : ∀ i, Measure (T i))
  [∀ i, IsProbabilityMeasure (ν i)] (f : Profile T → O)

/-- With one agent every AGV transfer is zero. -/
example (i : Unit) (r : Profile T) : (agv E (Measure.pi ν) f).transfer i r = 0 :=
  transfer_agv_eq_zero_of_card_eq_one E _ f Fintype.card_unit i r

/-- With one agent AGV is still BIC and budget balanced. -/
example (hpriv : E.IsPrivateValues) (F : Set O)
    (hmax : IsTotalValueMaximizingOn E (agv E (Measure.pi ν) f) F) :
    IsBIC E (agv E (Measure.pi ν) f) (Measure.pi ν)
        (independentBeliefs (isIndependentOfOpponents_pi ν)) ∧
      Mechanism.IsBudgetBalanced (agv E (Measure.pi ν) f) :=
  ⟨isBIC_agv E _ f _ hpriv F hmax, isBudgetBalanced_agv E _ f⟩

end OneAgent

/-! ### Outcomes without finiteness -/

/-- The AGV theorem applies with real outcomes and no finiteness of the outcome space. -/
example {I : Type*} [Fintype I] [DecidableEq I] {T : I → Type*} [∀ i, Finite (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (E : QuasilinearEnvironment I T ℝ) (ν : ∀ i, Measure (T i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (f : Profile T → ℝ) (F : Set ℝ) (hpriv : E.IsPrivateValues)
    (hmax : IsTotalValueMaximizingOn E (agv E (Measure.pi ν) f) F) :
    IsTotalValueMaximizingOn E (agv E (Measure.pi ν) f) F ∧
      IsBIC E (agv E (Measure.pi ν) f) (Measure.pi ν)
        (independentBeliefs (isIndependentOfOpponents_pi ν)) ∧
      Mechanism.IsBudgetBalanced (agv E (Measure.pi ν) f) :=
  agv_theorem E _ f _ hpriv F hmax

end MathEconLib.Examples.Mechanism.ExpectedExternality
