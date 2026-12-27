/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos
-/
module

public import MathEconLib.SingleParameter.IC
public import MathEconLib.ValueDistribution.Demand
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF

/-!
# Bilateral trade

A buyer with private value `v` and a seller with private cost `c` may trade one indivisible unit.
The value and the cost are drawn independently from `buyerLaw` and `sellerLaw`, supported on the
declared intervals `[valueLow, valueHigh]` and `[costLow, costHigh]`. A direct mechanism chooses a
trade probability, a payment out of the buyer and a receipt into the seller at each reported pair.

Each trader's interim allocation and transfer integrate the other side's report against its law.
The buyer's interim problem is a `SingleParameterProblem`. The seller's problem is one too after
reflecting her cost to the type `-c`: her trade probability, which falls with her cost, becomes an
allocation that rises with the type, and her utility `receipt - c * trade` becomes the usual
`type * allocation - payment` with payment `-receipt`. Bayesian incentive compatibility and interim
individual rationality are then the existing single-parameter predicates of the two reduced
problems, imposed at every type in the declared intervals.

Interim quantities are Bochner integrals, which are zero for a non-integrable integrand. Without
a guard, a transfer that diverges at a report would read as a zero interim transfer, and the
mechanism could pass both interim predicates. This can happen even at a report of probability
zero, which leaves every ex-ante expectation unchanged. So `IsInterimIntegrable` requires, at every
report in a trader's declared interval, that the trade slice and that trader's own transfer slice
be integrable against the other trader's law. Bayesian incentive compatibility and interim
individual rationality both include this guard. Under it the reduced-form payoffs are the expected
ex-post payoffs (`buyerProblem_payoff_eq_integral`, `sellerProblem_payoff_eq_integral`).

Ex-ante budget balance requires both transfer schedules to be integrable under the product law and
the buyer's expected payment to cover the seller's expected receipt. Without the integrability
guards a non-integrable schedule would have Bochner integral zero, and the comparison would be
vacuous.

## Main definitions

* `BilateralTrade.Environment`: The two independent type laws and their declared intervals.
* `BilateralTrade.BilateralMechanism`: Trade probabilities and transfer schedules.
* `BilateralMechanism.buyerProblem`, `BilateralMechanism.sellerProblem`: The interim problems.
* `BilateralMechanism.IsInterimIntegrable`: Integrable trade and own-transfer slices at every
  declared report.
* `BilateralMechanism.IsBayesIC`, `BilateralMechanism.IsInterimIR`,
  `BilateralMechanism.IsEfficient`, `BilateralMechanism.IsExAnteBudgetBalanced`: The four
  properties of the Myerson–Satterthwaite theorem.

## Main statements

* `BilateralMechanism.buyerProblem_payoff_eq_integral`,
  `BilateralMechanism.sellerProblem_payoff_eq_integral`: Under the guard, the reduced-form payoffs
  are expected ex-post payoffs.
* `BilateralMechanism.isBayesIC_iff`, `BilateralMechanism.isInterimIR_iff`: The reflected seller
  problem expresses the seller's own interim comparisons.
* `BilateralMechanism.integral_sellerRecv_le_integral_buyerPay`: Ex-ante budget balance compares the
  expected interim transfers.
* `BilateralMechanism.buyerTrade_eq_cdf`, `BilateralMechanism.sellerTrade_eq_probAtLeast`: Under
  efficiency the interim trade probabilities are the seller's cost CDF and the buyer's closed upper
  tail.

## References

Roger B. Myerson and Mark A. Satterthwaite (1983), *Efficient mechanisms for bilateral trading*,
Journal of Economic Theory **29**(2), 265–281.
[DOI](https://doi.org/10.1016/0022-0531(83)90048-0).

The model follows Daniel Lyng's Econlib, `MechanismDesign/Transfers/Bilateral/Environment.lean` at
commit
[`d7bd947`](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f),
Apache 2.0, restated on the single-parameter and value-distribution layers without densities.

## Tags

bilateral trade, myerson-satterthwaite, budget balance, individual rationality
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade

/-- A **bilateral-trade environment**: independent laws of the buyer's value and the seller's
cost, each supported on its declared interval. -/
structure Environment where
  /-- The law of the buyer's value. -/
  buyerLaw : ValueDistribution
  /-- The law of the seller's cost. -/
  sellerLaw : ValueDistribution
  /-- The lowest buyer value. -/
  valueLow : ℝ
  /-- The highest buyer value. -/
  valueHigh : ℝ
  /-- The lowest seller cost. -/
  costLow : ℝ
  /-- The highest seller cost. -/
  costHigh : ℝ
  /-- Buyer values lie in `[valueLow, valueHigh]` almost surely. -/
  buyer_supported : buyerLaw.IsSupportedOnInterval valueLow valueHigh
  /-- Seller costs lie in `[costLow, costHigh]` almost surely. -/
  seller_supported : sellerLaw.IsSupportedOnInterval costLow costHigh

/-- A **direct bilateral-trade mechanism**. At reported value `v` and cost `c` the unit is traded
with probability `trade v c`, the buyer pays `buyerPayment v c` and the seller receives
`sellerReceipt v c`. -/
structure BilateralMechanism where
  /-- Probability of trade at a reported value and cost. -/
  trade : ℝ → ℝ → ℝ
  /-- Trade probabilities lie in `[0, 1]`. -/
  trade_mem : ∀ v c, trade v c ∈ Icc (0 : ℝ) 1
  /-- Payment out of the buyer. -/
  buyerPayment : ℝ → ℝ → ℝ
  /-- Receipt into the seller. -/
  sellerReceipt : ℝ → ℝ → ℝ

/-- A law supported on an interval has a nonempty interval. -/
lemma le_of_isSupportedOnInterval {D : ValueDistribution} {a b : ℝ}
    (h : D.IsSupportedOnInterval a b) : a ≤ b := by
  by_contra hab
  have hempty : Icc a b = ∅ := Icc_eq_empty hab
  have : ∀ᵐ x ∂(D : Measure ℝ), False := by
    filter_upwards [h] with x hx
    rw [hempty] at hx
    exact hx
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
  exact IsProbabilityMeasure.ne_zero (D : Measure ℝ) this

/-- An integral of a function with values in `[0, 1]` against a probability law lies in `[0, 1]`,
whether or not the function is integrable. -/
lemma integral_mem_Icc (D : ValueDistribution) {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ∫ x, f x ∂(D : Measure ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x ↦ (hf x).1, ?_⟩
  have hnorm := norm_integral_le_of_norm_le_const (μ := (D : Measure ℝ)) (C := 1)
    (f := f) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hf x).1], (hf x).2⟩)
  rw [probReal_univ, mul_one] at hnorm
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hnorm)

namespace BilateralMechanism

variable (E : Environment) (M : BilateralMechanism)

/-! ## Interim quantities -/

/-- The buyer's interim trade probability at report `v`. -/
def buyerTrade (v : ℝ) : ℝ := ∫ c, M.trade v c ∂(E.sellerLaw : Measure ℝ)

/-- The buyer's interim payment at report `v`. -/
def buyerPay (v : ℝ) : ℝ := ∫ c, M.buyerPayment v c ∂(E.sellerLaw : Measure ℝ)

/-- The seller's interim trade probability at report `c`. -/
def sellerTrade (c : ℝ) : ℝ := ∫ v, M.trade v c ∂(E.buyerLaw : Measure ℝ)

/-- The seller's interim receipt at report `c`. -/
def sellerRecv (c : ℝ) : ℝ := ∫ v, M.sellerReceipt v c ∂(E.buyerLaw : Measure ℝ)

/-- The buyer's interim utility at value `v` from reporting truthfully. -/
def buyerUtility (v : ℝ) : ℝ := v * M.buyerTrade E v - M.buyerPay E v

/-- The seller's interim utility at cost `c` from reporting truthfully. -/
def sellerUtility (c : ℝ) : ℝ := M.sellerRecv E c - c * M.sellerTrade E c

lemma buyerTrade_mem (v : ℝ) : M.buyerTrade E v ∈ Icc (0 : ℝ) 1 :=
  integral_mem_Icc _ fun c ↦ M.trade_mem v c

lemma sellerTrade_mem (c : ℝ) : M.sellerTrade E c ∈ Icc (0 : ℝ) 1 :=
  integral_mem_Icc _ fun v ↦ M.trade_mem v c

/-! ## Reduced single-parameter problems -/

/-- The buyer's interim problem. Reports are values, and the buyer reports truthfully. -/
def buyerProblem : SingleParameterProblem ℝ where
  lowestType := E.valueLow
  highestType := E.valueHigh
  allocation := M.buyerTrade E
  allocation_range := M.buyerTrade_mem E
  payment := M.buyerPay E
  strategy := id

/-- The seller's interim problem, reflected to the type `-c`. A report `r` stands for the cost
`-r`, the allocation is the seller's trade probability and the payment is minus her receipt. -/
def sellerProblem : SingleParameterProblem ℝ where
  lowestType := -E.costHigh
  highestType := -E.costLow
  allocation r := M.sellerTrade E (-r)
  allocation_range r := M.sellerTrade_mem E (-r)
  payment r := -M.sellerRecv E (-r)
  strategy := id

/-- The buyer's truthful reduced-form utility is her interim utility. -/
lemma buyerProblem_U (v : ℝ) : (M.buyerProblem E).U v = M.buyerUtility E v := rfl

/-- The buyer's interim utility from reporting `v'` at value `v`. -/
lemma buyerProblem_payoff (v v' : ℝ) :
    (M.buyerProblem E).payoff v v' = v * M.buyerTrade E v' - M.buyerPay E v' := rfl

/-- The reflected seller's utility at type `-c` from report `-c'` is the seller's interim utility
from reporting cost `c'` at cost `c`. -/
lemma sellerProblem_payoff (c c' : ℝ) :
    (M.sellerProblem E).payoff (-c) (-c') = M.sellerRecv E c' - c * M.sellerTrade E c' := by
  change -c * M.sellerTrade E (- -c') - -M.sellerRecv E (- -c') = _
  rw [neg_neg]
  ring

/-- The reflected seller's truthful utility at type `-c` is her interim utility at cost `c`. -/
lemma sellerProblem_U (c : ℝ) : (M.sellerProblem E).U (-c) = M.sellerUtility E c :=
  sellerProblem_payoff E M c c

/-- Reflection maps the seller's cost interval onto the reflected type interval. -/
lemma neg_mem_sellerProblem_typeInterval {c : ℝ} :
    -c ∈ (M.sellerProblem E).typeInterval ↔ c ∈ Icc E.costLow E.costHigh := by
  change -c ∈ Icc (-E.costHigh) (-E.costLow) ↔ _
  rw [mem_Icc, mem_Icc, neg_le_neg_iff, neg_le_neg_iff, and_comm]

/-! ## Interim integrability and the payoff bridge -/

/-- **Interim integrability.** At every report in a trader's declared interval, the trade slice and
that trader's own transfer slice are integrable against the other trader's law. Without this guard
a divergent transfer at some report would have interim integral zero. -/
structure IsInterimIntegrable : Prop where
  /-- At every buyer report, the trade and payment slices are integrable against the cost law. -/
  buyer : ∀ v ∈ Icc E.valueLow E.valueHigh,
    Integrable (fun c ↦ M.trade v c) (E.sellerLaw : Measure ℝ) ∧
      Integrable (fun c ↦ M.buyerPayment v c) (E.sellerLaw : Measure ℝ)
  /-- At every seller report, the trade and receipt slices are integrable against the value
  law. -/
  seller : ∀ c ∈ Icc E.costLow E.costHigh,
    Integrable (fun v ↦ M.trade v c) (E.buyerLaw : Measure ℝ) ∧
      Integrable (fun v ↦ M.sellerReceipt v c) (E.buyerLaw : Measure ℝ)

variable {E M} in
/-- **Guarded buyer payoff bridge.** Under interim integrability, the buyer's reduced-form payoff at
value `v` from a declared report `v'` is her expected ex-post payoff. -/
theorem buyerProblem_payoff_eq_integral (h : M.IsInterimIntegrable E) {v' : ℝ}
    (hv' : v' ∈ Icc E.valueLow E.valueHigh) (v : ℝ) :
    (M.buyerProblem E).payoff v v' =
      ∫ c, (v * M.trade v' c - M.buyerPayment v' c) ∂(E.sellerLaw : Measure ℝ) := by
  rw [buyerProblem_payoff, buyerTrade, buyerPay,
    integral_sub ((h.buyer v' hv').1.const_mul v) (h.buyer v' hv').2, integral_const_mul]

variable {E M} in
/-- **Guarded seller payoff bridge.** Under interim integrability, the reflected seller's payoff at
type `-c` from a declared report `-c'` is her expected ex-post payoff at cost `c` from reporting
`c'`. -/
theorem sellerProblem_payoff_eq_integral (h : M.IsInterimIntegrable E) {c' : ℝ}
    (hc' : c' ∈ Icc E.costLow E.costHigh) (c : ℝ) :
    (M.sellerProblem E).payoff (-c) (-c') =
      ∫ v, (M.sellerReceipt v c' - c * M.trade v c') ∂(E.buyerLaw : Measure ℝ) := by
  rw [sellerProblem_payoff, sellerRecv, sellerTrade,
    integral_sub (h.seller c' hc').2 ((h.seller c' hc').1.const_mul c), integral_const_mul]

/-! ## The four properties -/

/-- **Bayesian incentive compatibility**: the interim quantities are guarded by
`IsInterimIntegrable`, and truthful reporting is interim optimal for every buyer value and every
seller cost in the declared intervals. -/
def IsBayesIC : Prop :=
  M.IsInterimIntegrable E ∧
    SingleParameterProblem.HasTypeDeviationIC (M.buyerProblem E) ∧
    SingleParameterProblem.HasTypeDeviationIC (M.sellerProblem E)

/-- **Interim individual rationality** with zero outside options: the interim quantities are
guarded by `IsInterimIntegrable`, and every buyer value and seller cost in the declared intervals
has nonnegative interim utility. -/
def IsInterimIR : Prop :=
  M.IsInterimIntegrable E ∧
    (M.buyerProblem E).IsIndividuallyRational ∧ (M.sellerProblem E).IsIndividuallyRational

/-- **Ex-post efficiency** on the declared intervals: trade exactly when the cost does not
exceed the value. -/
def IsEfficient : Prop :=
  ∀ v ∈ Icc E.valueLow E.valueHigh, ∀ c ∈ Icc E.costLow E.costHigh,
    M.trade v c = if c ≤ v then 1 else 0

/-- **Ex-ante weak budget balance**: both transfer schedules are integrable under the product law
and the buyer's expected payment covers the seller's expected receipt. -/
def IsExAnteBudgetBalanced : Prop :=
  Integrable (fun x : ℝ × ℝ ↦ M.buyerPayment x.1 x.2)
      ((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ)) ∧
    Integrable (fun x : ℝ × ℝ ↦ M.sellerReceipt x.1 x.2)
      ((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ)) ∧
    0 ≤ ∫ x, (M.buyerPayment x.1 x.2 - M.sellerReceipt x.1 x.2)
      ∂((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ))

/-- Bayesian incentive compatibility in the traders' own terms. -/
theorem isBayesIC_iff :
    M.IsBayesIC E ↔
      M.IsInterimIntegrable E ∧
      (∀ v ∈ Icc E.valueLow E.valueHigh, ∀ v' ∈ Icc E.valueLow E.valueHigh,
        v * M.buyerTrade E v' - M.buyerPay E v' ≤ v * M.buyerTrade E v - M.buyerPay E v) ∧
      (∀ c ∈ Icc E.costLow E.costHigh, ∀ c' ∈ Icc E.costLow E.costHigh,
        M.sellerRecv E c' - c * M.sellerTrade E c' ≤ M.sellerRecv E c - c * M.sellerTrade E c) := by
  constructor
  · rintro ⟨hI, hb, hs⟩
    refine ⟨hI, fun v hv v' hv' ↦ hb.typeDeviationIC v hv v' hv', fun c hc c' hc' ↦ ?_⟩
    have := hs.typeDeviationIC (-c) ((M.neg_mem_sellerProblem_typeInterval E).mpr hc)
      (-c') ((M.neg_mem_sellerProblem_typeInterval E).mpr hc')
    rwa [show (M.sellerProblem E).strategy (-c) = -c from rfl,
      show (M.sellerProblem E).strategy (-c') = -c' from rfl, sellerProblem_payoff,
      sellerProblem_payoff] at this
  · rintro ⟨hI, hb, hs⟩
    refine ⟨hI, ⟨fun v hv v' hv' ↦ hb v hv v' hv'⟩, ⟨fun r hr r' hr' ↦ ?_⟩⟩
    rw [← neg_neg r, ← neg_neg r'] at *
    have h := hs (-r) ((M.neg_mem_sellerProblem_typeInterval E).mp hr) (-r')
      ((M.neg_mem_sellerProblem_typeInterval E).mp hr')
    rw [← sellerProblem_payoff, ← sellerProblem_payoff] at h
    exact h

/-- Interim individual rationality in the traders' own terms. -/
theorem isInterimIR_iff :
    M.IsInterimIR E ↔
      M.IsInterimIntegrable E ∧
      (∀ v ∈ Icc E.valueLow E.valueHigh, 0 ≤ M.buyerUtility E v) ∧
      (∀ c ∈ Icc E.costLow E.costHigh, 0 ≤ M.sellerUtility E c) := by
  constructor
  · rintro ⟨hI, hb, hs⟩
    refine ⟨hI, fun v hv ↦ hb v hv, fun c hc ↦ ?_⟩
    have := hs (-c) ((M.neg_mem_sellerProblem_typeInterval E).mpr hc)
    rwa [SingleParameterProblem.U, show (M.sellerProblem E).strategy (-c) = -c from rfl,
      sellerProblem_payoff] at this
  · rintro ⟨hI, hb, hs⟩
    refine ⟨hI, fun v hv ↦ hb v hv, fun r hr ↦ ?_⟩
    rw [← neg_neg r] at hr ⊢
    have := hs (-r) ((M.neg_mem_sellerProblem_typeInterval E).mp hr)
    rwa [SingleParameterProblem.U, show (M.sellerProblem E).strategy (- -r) = - -r from rfl,
      sellerProblem_payoff]

/-- **Budget balance compares expected interim transfers.** By Fubini, ex-ante budget balance
says that the seller's expected interim receipt is at most the buyer's expected interim payment. -/
theorem integral_sellerRecv_le_integral_buyerPay (h : M.IsExAnteBudgetBalanced E) :
    ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) ≤
      ∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ) := by
  obtain ⟨hb, hs, hbal⟩ := h
  rw [integral_sub hb hs, sub_nonneg, integral_prod _ hb, integral_prod_symm _ hs] at hbal
  exact hbal

/-! ## Efficient interim trade -/

/-- Under efficiency, the buyer's interim trade probability is the seller's cost CDF. -/
theorem buyerTrade_eq_cdf (heff : M.IsEfficient E) {v : ℝ} (hv : v ∈ Icc E.valueLow E.valueHigh) :
    M.buyerTrade E v = cdf (E.sellerLaw : Measure ℝ) v := by
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, buyerTrade]
  refine integral_congr_ae ?_
  filter_upwards [E.seller_supported] with c hc
  rw [heff v hv c hc]
  by_cases hcv : c ≤ v
  · simp [hcv]
  · simp [hcv]

/-- Under efficiency, the seller's interim trade probability is the buyer's closed upper tail. -/
theorem sellerTrade_eq_probAtLeast (heff : M.IsEfficient E) {c : ℝ}
    (hc : c ∈ Icc E.costLow E.costHigh) :
    M.sellerTrade E c = E.buyerLaw.probAtLeast c := by
  rw [ValueDistribution.probAtLeast, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
    ← integral_indicator_one measurableSet_Ici, sellerTrade]
  refine integral_congr_ae ?_
  filter_upwards [E.buyer_supported] with v hv
  rw [heff v hv c hc]
  by_cases hcv : c ≤ v
  · simp [hcv]
  · simp [hcv]

end BilateralMechanism

end MathEconLib.BilateralTrade
