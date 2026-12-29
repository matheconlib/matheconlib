/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.FiniteBeliefs
public import MathEconLib.Mechanism.Choice
public import MathEconLib.Mechanism.Core.BayesianIC

/-!
# Crémer–McLean full surplus extraction

With finitely many agents, finite type spaces and a finite prior whose type marginals are positive
and whose rows are convexly independent, every outcome rule can be paired with transfers that
make it Bayesian incentive compatible, leave every type zero interim utility, and collect the
whole expected value of the selected outcome as revenue. Choosing an outcome rule that maximizes
total value on a feasible set gives the sufficient direction of Crémer and McLean's Theorem 2:
the seller extracts the full expected surplus.

The transfers have two parts. The base part charges each agent its value of the selected outcome
at the reported profile, so truthful utility is zero at every profile. The lottery part charges
`K` times a lottery `ℓ i r` on opponents' types at the reported type `r`. The lottery is centered
at the reported type: it has zero conditional expectation under the belief of type `r` and positive
conditional expectation under the belief of every other type. So it costs nothing in expectation
after a truthful report and costs a positive amount after a misreport. Once `K` times each of these
positive expectations dominates the largest pointwise gain from misreporting, truth-telling is
optimal.
The incentive step does not use efficiency or the form of the base transfers: lotteries make any
mechanism BIC whose misreporting gains are bounded (`isBIC_withLotteries`).

Values may be interdependent, and the prior need not have full support: every type of every
agent has positive marginal probability, but a profile may have probability zero. Convex
independence is stated on the prior's own rows (`IsConvexlyIndependent`), so no choice of beliefs
at null types enters the hypothesis. The lottery comes from the centered-separation iff
`FiniteMixture.not_isMixture_iff_exists_centered`, and expected revenue is computed with
`ConditionalBeliefs.integral_insert`.

## Main definitions

* `DirectMechanism.Quasilinear.withLotteries M K ℓ`: `M` with each agent charged `K` times its
  lottery at the reported type.
* `DirectMechanism.Quasilinear.chargeReportedValue E f`: outcome rule `f`, with each agent
  charged its value of the selected outcome at the reported profile.
* `QuasilinearEnvironment.optionalSale w`: one indivisible object, with the winner's value `w`
  possibly depending on every agent's type, and outcome `Option I` so that the seller may keep it
  (`none`, worth zero). Mandatory sale is the feasible set `Set.range some`.

## Main statements

* `DirectMechanism.Quasilinear.isBIC_withLotteries_iff`: with zero mean at truth, BIC holds
  exactly when the scaled expected charge covers each base interim deviation gain.
* `DirectMechanism.Quasilinear.isBIC_withLotteries`: lotteries make any mechanism with bounded
  misreporting gains BIC.
* `DirectMechanism.Quasilinear.interimUtility_withLotteries_self`,
  `DirectMechanism.Quasilinear.expect_revenue_withLotteries`: lotteries leave truthful interim
  utility and expected revenue unchanged.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_of_outcome`: full extraction of the
  expected value of any outcome rule.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction`: for a supplied total-value
  maximizer on a feasible set `F`, total-value maximizing on `F`, BIC, zero interim utility and
  full surplus extraction.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_optionalSale`: the single-object
  auction in which the seller may keep the object, efficient on all of `Option I`.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_mandatorySale`: the single-object
  auction in which the object must be sold, efficient on `Set.range some`.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096). The Bayesian statement here is the
sufficient direction of their Theorem 2: convex independence implies full extraction. The converse
direction and the dominant-strategy version are not formalized.

## Implementation notes

Ported from the standalone formalization by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz (Palomar entry PALOMAR-2026-10-02-000003 v1, source
https://github.com/Arthur742Ramos/cremer-mclean-lean at commit `e0578ad`). Code adapted from it is
covered by the BSD-3-Clause notice in `licenses/cremer-mclean-lean.txt`. The source assumed a
full-support prior summing to one, nonnegative values and a nonempty set of agents.
Normalization is automatic for `FinDist`, nonnegative values are not used, full support is
weakened to positive type marginals, and nonempty agents is needed only to choose a winner in the
mandatory-sale corollary. The
source's threshold `K ≥ V / δ + 1` with a uniform margin `δ` is replaced by the pairwise condition
`V ≤ K * margin` in `isBIC_withLotteries`.

Interim individual rationality is stated as the equality `interimUtility … i s s = 0`, pending a
library-wide interim IR predicate.

## Tags

mechanism design, full surplus extraction, correlated types, convex independence, Bayesian
incentive compatibility, interdependent values
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.Probability MathEconLib.GameTheory.BayesianPrior

open scoped BigOperators

namespace MathEconLib.Mechanism

open Choice

variable {I : Type*} {Θ : I → Type*} {O : Type*}

namespace QuasilinearEnvironment

/-- One indivisible object. The outcome `some i` gives the object to `i`, who values it at `w i θ`,
which may depend on every agent's type; the outcome `none` is no sale, worth zero to everyone.
A mandatory sale is the feasible set `Set.range some`. -/
def optionalSale [DecidableEq I] (w : (i : I) → Profile Θ → ℝ) :
    QuasilinearEnvironment I Θ (Option I) where
  value i θ o := if o = some i then w i θ else 0

/-- Total value of a sale to `j` is `j`'s value, and of no sale is zero. -/
theorem totalValue_optionalSale [Fintype I] [DecidableEq I] (w : (i : I) → Profile Θ → ℝ)
    (θ : Profile Θ) (o : Option I) :
    (optionalSale w).totalValue θ o = o.elim 0 (w · θ) := by
  cases o <;> simp [optionalSale, totalValue]

end QuasilinearEnvironment

namespace DirectMechanism.Quasilinear

section Lotteries

variable [DecidableEq I]

/-- The mechanism `M` with each agent additionally charged `K` times its lottery at the reported
type, evaluated at the reported opponents' types. -/
def withLotteries (M : DirectMechanism I Θ O) (K : ℝ) (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) :
    DirectMechanism I Θ O where
  outcome := M.outcome
  transfer i r := M.transfer i r - K * ℓ i (r i) (drop i r)

omit [DecidableEq I] in
@[simp] theorem outcome_withLotteries (M : DirectMechanism I Θ O) (K : ℝ)
    (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) :
    (withLotteries M K ℓ).outcome = M.outcome := rfl

omit [DecidableEq I] in
@[simp] theorem transfer_withLotteries (M : DirectMechanism I Θ O) (K : ℝ)
    (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) (i : I) (r : Profile Θ) :
    (withLotteries M K ℓ).transfer i r = M.transfer i r - K * ℓ i (r i) (drop i r) := rfl

/-- Utility under `withLotteries` is the base utility minus the scaled lottery at the report. -/
theorem utility_withLotteries (E : QuasilinearEnvironment I Θ O) (M : DirectMechanism I Θ O)
    (K : ℝ) (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) (i : I) (θ : Profile Θ) (s : Θ i)
    (θo : OpponentProfile Θ i) :
    E.utility (withLotteries M K ℓ) i θ (insert i s θo) =
      E.utility M i θ (insert i s θo) - K * ℓ i s θo := by
  simp [QuasilinearEnvironment.utility, add_sub_assoc]

variable [Fintype I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]
  (E : QuasilinearEnvironment I Θ O) (M : DirectMechanism I Θ O) (d : FinDist (Profile Θ))

/-- Interim utility under finite-prior beliefs is the conditional expectation of utility, with
opponents' types shared by the true and the reported profile. -/
theorem interimUtility_finDistBeliefs (i : I) (s r : Θ i) :
    interimUtility E M d.toMeasure (finDistBeliefs d) i s r =
      (condBelief d i s).expect (fun θo ↦ E.utility M i (insert i s θo) (insert i r θo)) := by
  rw [interimUtility_eq_integral, integral_finDistBeliefs]
  simp only [update_insert]

/-- Interim utility under `withLotteries` is the base interim utility minus `K` times the
lottery's conditional expectation at the true type. -/
theorem interimUtility_withLotteries (K : ℝ) (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ)
    (i : I) (s r : Θ i) :
    interimUtility E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) i s r =
      interimUtility E M d.toMeasure (finDistBeliefs d) i s r -
        K * (condBelief d i s).expect (ℓ i r) := by
  simp only [interimUtility_finDistBeliefs, utility_withLotteries]
  rw [FinDist.expect_sub]
  congr 1
  exact FinDist.expect_smul _ K (ℓ i r)

variable {E M d}

/-- Lotteries with zero conditional mean at the truth leave truthful interim utility unchanged. -/
theorem interimUtility_withLotteries_self {K : ℝ} {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) (i : I) (s : Θ i) :
    interimUtility E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) i s s =
      interimUtility E M d.toMeasure (finDistBeliefs d) i s s := by
  rw [interimUtility_withLotteries, hzero, mul_zero, sub_zero]

/-- With zero conditional mean at truthful reports, adding scaled lottery charges gives a BIC
mechanism exactly when each base interim gain from misreporting is at most the scaled expected
charge for that report, evaluated under the true type's belief. -/
theorem isBIC_withLotteries_iff {K : ℝ} {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) :
    IsBIC E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) ↔
      ∀ i (s r : Θ i), s ≠ r →
        interimUtility E M d.toMeasure (finDistBeliefs d) i s r -
          interimUtility E M d.toMeasure (finDistBeliefs d) i s s ≤
            K * (condBelief d i s).expect (ℓ i r) := by
  constructor
  · intro h i s r _
    have hreport := h.bic i s (Set.mem_univ _) r (Set.mem_univ _)
    rw [interimUtility_withLotteries_self hzero, interimUtility_withLotteries] at hreport
    exact sub_le_comm.mp hreport
  · intro h
    refine ⟨fun _ _ _ _ _ ↦ Integrable.of_finite, fun i s _ r _ ↦ ?_⟩
    by_cases hsr : s = r
    · subst r
      exact le_rfl
    rw [interimUtility_withLotteries_self hzero, interimUtility_withLotteries]
    exact sub_le_comm.mp (h i s r hsr)

/-- Lotteries make a mechanism Bayesian incentive compatible under finite-prior beliefs. The base
mechanism `M` may be arbitrary as long as no misreport gains more than `V` at any profile. Each
lottery has zero conditional mean at its own type, and `K` times its conditional mean at any other
true type is at least `V`. -/
theorem isBIC_withLotteries {K V : ℝ} {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hgain : ∀ i (s r : Θ i) (θo : OpponentProfile Θ i),
      E.utility M i (insert i s θo) (insert i r θo) ≤
        E.utility M i (insert i s θo) (insert i s θo) + V)
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0)
    (hK : ∀ i (r s : Θ i), s ≠ r → V ≤ K * (condBelief d i s).expect (ℓ i r)) :
    IsBIC E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) := by
  apply (isBIC_withLotteries_iff hzero).mpr
  intro i s r hsr
  rw [interimUtility_finDistBeliefs, interimUtility_finDistBeliefs]
  have hle := FinDist.expect_mono (condBelief d i s) _ _
    fun θo ↦ (hgain i s r θo).trans_eq (add_comm _ V)
  rw [FinDist.expect_const_add] at hle
  exact (sub_le_iff_le_add.mpr hle).trans (hK i r s hsr)

/-- Lotteries with zero conditional mean at every type leave expected revenue unchanged. Each
lottery integrates to zero against the prior by disintegration through the finite-prior beliefs
(`ConditionalBeliefs.integral_insert`). -/
theorem expect_revenue_withLotteries {K : ℝ} {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) :
    d.expect (withLotteries M K ℓ).revenue = d.expect M.revenue := by
  have hlot (i : I) : d.expect (fun θ ↦ ℓ i (θ i) (drop i θ)) = 0 := by
    rw [FinDist.expect_eq_integral, ← (finDistBeliefs d).integral_insert i
      (measurable_of_countable _) (FinDist.integrable_toMeasure d _)]
    simp only [insert_self, drop_insert, integral_finDistBeliefs, hzero, integral_zero]
  have hrev : (withLotteries M K ℓ).revenue =
      M.revenue + ∑ i, fun θ ↦ K * ℓ i (θ i) (drop i θ) := by
    funext θ
    simp only [Mechanism.revenue, transfer_withLotteries, Finset.sum_sub_distrib, Pi.add_apply,
      Finset.sum_apply]
    ring
  have hterm (i : I) : d.expect (fun θ ↦ K * ℓ i (θ i) (drop i θ)) = 0 := by
    rw [show (fun θ : Profile Θ ↦ K * ℓ i (θ i) (drop i θ)) =
        K • fun θ ↦ ℓ i (θ i) (drop i θ) from rfl, FinDist.expect_smul, hlot, smul_zero]
  have hextra : d.expect (∑ i, fun θ ↦ K * ℓ i (θ i) (drop i θ)) = 0 := by
    simp only [FinDist.expect_eq_sum, Finset.sum_apply, Finset.smul_sum] at hterm ⊢
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  rw [hrev, FinDist.expect_add, hextra, add_zero]

end Lotteries

section Extraction

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Outcome rule `f`, with each agent charged its value of the selected outcome at the reported
profile. -/
def chargeReportedValue (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O) :
    DirectMechanism I Θ O where
  outcome := f
  transfer i r := -E.value i r (f r)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] in
/-- Truthful reports leave every agent zero utility. -/
theorem utility_chargeReportedValue_self (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O)
    (i : I) (θ : Profile Θ) : E.utility (chargeReportedValue E f) i θ θ = 0 := by
  simp [chargeReportedValue]

omit [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] in
/-- Charging each agent its reported value collects the total value of the selected outcome. -/
theorem revenue_chargeReportedValue (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O)
    (θ : Profile Θ) : (chargeReportedValue E f).revenue θ = E.totalValue θ (f θ) := by
  simp [chargeReportedValue, QuasilinearEnvironment.totalValue]

/-- A bound on every value of every selected outcome, over all true and reported profiles. -/
private def valueBound (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O) : ℝ :=
  ∑ i, ∑ θ, ∑ r, |E.value i θ (f r)|

omit [∀ i, DecidableEq (Θ i)] in
/-- Every value of a selected outcome is bounded by `valueBound`. -/
private theorem abs_value_le_valueBound (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O)
    (i : I) (θ r : Profile Θ) : |E.value i θ (f r)| ≤ valueBound E f := by
  unfold valueBound
  calc |E.value i θ (f r)| ≤ ∑ r', |E.value i θ (f r')| :=
        Finset.single_le_sum (f := fun r' ↦ |E.value i θ (f r')|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    _ ≤ ∑ θ', ∑ r', |E.value i θ' (f r')| :=
        Finset.single_le_sum (f := fun θ' ↦ ∑ r', |E.value i θ' (f r')|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ θ)
    _ ≤ ∑ j, ∑ θ', ∑ r', |E.value j θ' (f r')| :=
        Finset.single_le_sum (f := fun j ↦ ∑ θ', ∑ r', |E.value j θ' (f r')|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)

variable [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]

/-- Full extraction for an arbitrary outcome rule. Under positive marginals and convex independence,
the outcome rule `f` can be paired with transfers that make it Bayesian incentive compatible under
the finite-prior beliefs, give every type zero interim utility, and collect the expected total value
of `f` as expected revenue. Values may be interdependent. -/
theorem exists_fullSurplusExtraction_of_outcome (E : QuasilinearEnvironment I Θ O)
    {d : FinDist (Profile Θ)} (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d)
    (f : Profile Θ → O) :
    ∃ M : DirectMechanism I Θ O, M.outcome = f ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (f θ)) := by
  choose ℓ hzero hmargin using exists_separating_lottery hpos h
  set M₀ := chargeReportedValue E f
  set V := 2 * valueBound E f
  -- The scale dominates the misreporting gain against every positive lottery margin.
  set K : ℝ := ∑ i, ∑ r : Θ i, ∑ s : Θ i,
    if s ≠ r then V / (condBelief d i s).expect (ℓ i r) else 0 with hKdef
  have hV : 0 ≤ V := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hterm (i : I) (r s : Θ i) :
      0 ≤ (if s ≠ r then V / (condBelief d i s).expect (ℓ i r) else (0 : ℝ)) := by
    split_ifs with hsr
    · exact div_nonneg hV (hmargin i r s hsr).le
    · exact le_rfl
  have hK (i : I) (r s : Θ i) (hsr : s ≠ r) : V ≤ K * (condBelief d i s).expect (ℓ i r) := by
    have hm := hmargin i r s hsr
    have hle : V / (condBelief d i s).expect (ℓ i r) ≤ K := by
      calc V / (condBelief d i s).expect (ℓ i r)
          = (if s ≠ r then V / (condBelief d i s).expect (ℓ i r) else 0) := by simp [hsr]
        _ ≤ ∑ s' : Θ i, (if s' ≠ r then V / (condBelief d i s').expect (ℓ i r) else 0) :=
          Finset.single_le_sum (fun s' _ ↦ hterm i r s') (Finset.mem_univ s)
        _ ≤ ∑ r' : Θ i, ∑ s' : Θ i,
              (if s' ≠ r' then V / (condBelief d i s').expect (ℓ i r') else 0) :=
          Finset.single_le_sum (f := fun r' ↦ ∑ s' : Θ i,
              (if s' ≠ r' then V / (condBelief d i s').expect (ℓ i r') else 0))
            (fun r' _ ↦ Finset.sum_nonneg fun s' _ ↦ hterm i r' s') (Finset.mem_univ r)
        _ ≤ K :=
          Finset.single_le_sum (f := fun i' ↦ ∑ r' : Θ i', ∑ s' : Θ i',
              (if s' ≠ r' then V / (condBelief d i' s').expect (ℓ i' r') else 0))
            (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun s' _ ↦ hterm i' r' s')
            (Finset.mem_univ i)
    calc V = V / (condBelief d i s).expect (ℓ i r) * (condBelief d i s).expect (ℓ i r) :=
          (div_mul_cancel₀ V hm.ne').symm
      _ ≤ K * (condBelief d i s).expect (ℓ i r) := mul_le_mul_of_nonneg_right hle hm.le
  have hgain (i : I) (s r : Θ i) (θo : OpponentProfile Θ i) :
      E.utility M₀ i (insert i s θo) (insert i r θo) ≤
        E.utility M₀ i (insert i s θo) (insert i s θo) + V := by
    rw [utility_chargeReportedValue_self, zero_add]
    simp only [M₀, chargeReportedValue, QuasilinearEnvironment.utility]
    have h1 := abs_value_le_valueBound E f i (insert i s θo) (insert i r θo)
    have h2 := abs_value_le_valueBound E f i (insert i r θo) (insert i r θo)
    have := neg_abs_le (E.value i (insert i r θo) (f (insert i r θo)))
    have := le_abs_self (E.value i (insert i s θo) (f (insert i r θo)))
    simp only [V]
    linarith
  refine ⟨withLotteries M₀ K ℓ, rfl, isBIC_withLotteries hgain hzero hK, fun i s ↦ ?_, ?_⟩
  · rw [interimUtility_withLotteries_self hzero, interimUtility_finDistBeliefs]
    simp only [M₀, utility_chargeReportedValue_self, FinDist.expect_const]
  · rw [expect_revenue_withLotteries hzero]
    exact congrArg d.expect (funext (revenue_chargeReportedValue E f))

/-- Crémer–McLean full surplus extraction. Under positive marginals and convex independence, a
supplied total-value maximizer `f` over the feasible set `F` can be implemented by a mechanism that
maximizes total value on `F`, is Bayesian incentive compatible under the finite-prior beliefs,
gives every type zero interim utility, and has expected revenue equal to expected total value. -/
theorem exists_fullSurplusExtraction (E : QuasilinearEnvironment I Θ O)
    {d : FinDist (Profile Θ)} (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d)
    {F : Set O} {f : Profile Θ → O}
    (hf : ∀ θ, f θ ∈ ChoiceFunction.ofValue (E.totalValue θ) F) :
    ∃ M : DirectMechanism I Θ O, M.outcome = f ∧
      IsTotalValueMaximizingOn E M F ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (f θ)) := by
  obtain ⟨M, rfl, hbic, hzero, hrev⟩ := exists_fullSurplusExtraction_of_outcome E hpos h f
  exact ⟨M, rfl, hf, hbic, hzero, hrev⟩

/-- Crémer–McLean for one indivisible object that the seller may keep, with interdependent and
possibly negative values. Under positive marginals and convex independence, the object goes to a
highest-value agent when the highest value is positive and is kept when it is negative; when it is
zero, either outcome is efficient and the theorem allows both. The transfers make the mechanism
Bayesian incentive compatible, leave every type zero interim utility, and collect the expected
efficient surplus as revenue. -/
theorem exists_fullSurplusExtraction_optionalSale (w : (i : I) → Profile Θ → ℝ)
    {d : FinDist (Profile Θ)} (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ (Option I),
      IsTotalValueMaximizingOn (QuasilinearEnvironment.optionalSale w) M Set.univ ∧
      (∀ θ, 0 ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      (∀ θ j, w j θ ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      IsBIC (QuasilinearEnvironment.optionalSale w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.optionalSale w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ (M.outcome θ).elim 0 (w · θ)) := by
  choose f hf using fun θ : Profile Θ ↦
    Finite.exists_max ((QuasilinearEnvironment.optionalSale w).totalValue θ)
  obtain ⟨M, rfl, hmax, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction (QuasilinearEnvironment.optionalSale w) hpos h (F := Set.univ)
      fun θ ↦ (ChoiceFunction.mem_ofValue _).mpr
        ⟨Set.mem_univ _, isMaxOn_iff.mpr fun o _ ↦ hf θ o⟩
  simp only [QuasilinearEnvironment.totalValue_optionalSale] at hf hrev
  exact ⟨M, hmax, fun θ ↦ hf θ none, fun θ j ↦ hf θ (some j), hbic, hzero, hrev⟩

/-- Crémer–McLean for one indivisible object that must be sold, with interdependent values: the
feasible set `Set.range some` of `QuasilinearEnvironment.optionalSale`. Under positive marginals
and convex independence, the object goes to a highest-value agent, with transfers that make the
mechanism Bayesian incentive compatible, leave every type zero interim utility, and collect the
expected highest value as revenue. -/
theorem exists_fullSurplusExtraction_mandatorySale [Nonempty I] (w : (i : I) → Profile Θ → ℝ)
    {d : FinDist (Profile Θ)} (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ (Option I),
      IsTotalValueMaximizingOn (QuasilinearEnvironment.optionalSale w) M (Set.range some) ∧
      (∀ θ j, w j θ ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      IsBIC (QuasilinearEnvironment.optionalSale w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.optionalSale w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ (M.outcome θ).elim 0 (w · θ)) := by
  choose g hg using fun θ : Profile Θ ↦ Finite.exists_max (w · θ)
  obtain ⟨M, hM, hmax, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction (QuasilinearEnvironment.optionalSale w) hpos h
      (F := Set.range some) (f := fun θ ↦ some (g θ)) fun θ ↦ (ChoiceFunction.mem_ofValue _).mpr
        ⟨⟨g θ, rfl⟩, isMaxOn_iff.mpr <| by
          rintro _ ⟨j, rfl⟩
          simp only [QuasilinearEnvironment.totalValue_optionalSale, Option.elim_some]
          exact hg θ j⟩
  refine ⟨M, hmax, fun θ j ↦ ?_, hbic, hzero, ?_⟩
  · rw [hM]
    exact hg θ j
  · rw [hrev, hM]
    simp only [QuasilinearEnvironment.totalValue_optionalSale]

end Extraction

end DirectMechanism.Quasilinear

end MathEconLib.Mechanism
