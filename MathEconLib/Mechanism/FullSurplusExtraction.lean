/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.FiniteBeliefs
public import MathEconLib.Mechanism.Choice
public import MathEconLib.Mechanism.Core.BayesianIC

/-!
# Crémer–McLean full surplus extraction

With finitely many agents, finite type spaces and a finite prior whose conditional beliefs are
convexly independent, every outcome rule can be paired with transfers that make it Bayesian
incentive compatible, leave every type zero interim utility, and collect the whole expected
value of the selected outcome as revenue. Choosing an efficient outcome rule gives Crémer and
McLean's theorem: the seller extracts the full expected surplus.

The transfers have two parts. The base part charges each agent its value of the selected outcome
at the reported profile, so truthful utility is zero at every profile. The lottery part charges
`K` times a lottery `ℓ i r` on opponents' types at the reported type `r`. The lottery has zero
conditional expectation at the true type and positive conditional expectation at every other
type. Once `K` dominates the largest pointwise gain from misreporting, truth-telling is optimal.
The incentive step does not use efficiency or the form of the base transfers: lotteries make any
mechanism BIC whose misreporting gains are bounded (`isBIC_withLotteries`).

Values may be interdependent, and the prior need not have full support. Beliefs at null types
are those of `BayesianPrior.finDistBeliefs`, and convex independence is imposed on them.

## Main definitions

* `DirectMechanism.Quasilinear.withLotteries M K ℓ`: `M` with each agent charged `K` times its
  lottery at the reported type.
* `DirectMechanism.Quasilinear.chargeReportedValue E f`: outcome rule `f`, with each agent
  charged its value of the selected outcome at the reported profile.
* `QuasilinearEnvironment.singleObject w`: one indivisible object, with the winner's value `w`
  possibly depending on every agent's type.
* `QuasilinearEnvironment.optionalSale w`: the same object, with outcome `Option I` so that the
  seller may keep it (`none`, worth zero).

## Main statements

* `DirectMechanism.Quasilinear.isBIC_withLotteries`: lotteries make any mechanism with bounded
  misreporting gains BIC.
* `DirectMechanism.Quasilinear.interimUtility_withLotteries_self`,
  `DirectMechanism.Quasilinear.expect_revenue_withLotteries`: lotteries leave truthful interim
  utility and expected revenue unchanged.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_of_outcome`: full extraction of the
  expected value of any outcome rule.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction`: efficient, BIC, zero interim
  utility and full surplus extraction, for finitely many outcomes.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_singleObject`: the single-object
  auction in which the object must be sold.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction_optionalSale`: the single-object
  auction in which the seller may keep the object, efficient on the feasible set `Option I`.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096). The Bayesian statement corresponds to their
Theorem 2; the dominant-strategy version is not formalized.

## Implementation notes

Ported from the standalone formalization by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz (Palomar entry PALOMAR-2026-10-02-000003 v1, source
https://github.com/Arthur742Ramos/cremer-mclean-lean at commit `e0578ad`, BSD-3-Clause). The
source assumed a full-support prior summing to one, nonnegative values and a nonempty set of
agents. Normalization is automatic for `FinDist`, nonnegative values and full support are not
used, and nonempty agents is needed only to choose a winner in the forced-sale corollary. The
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

variable {I : Type*} {Θ : I → Type*} {O : Type*}

namespace QuasilinearEnvironment

/-- One indivisible object. The outcome is the agent who receives it; the winner values it at
`w i θ`, which may depend on every agent's type, and everyone else values it at zero. -/
def singleObject [DecidableEq I] (w : (i : I) → Profile Θ → ℝ) : QuasilinearEnvironment I Θ I where
  value i θ o := if o = i then w i θ else 0

/-- Total value of giving the object to `o` is the winner's value. -/
theorem totalValue_singleObject [Fintype I] [DecidableEq I] (w : (i : I) → Profile Θ → ℝ)
    (θ : Profile Θ) (o : I) : (singleObject w).totalValue θ o = w o θ := by
  simp [singleObject, totalValue]

/-- One indivisible object that the seller may keep. The outcome `some i` gives the object to
`i`, who values it at `w i θ`; the outcome `none` is no sale, worth zero to everyone. -/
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
    IsBIC E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) where
  integrable _ _ _ _ _ := Integrable.of_finite
  bic i s _ r _ := by
    by_cases hrs : r = s
    · rw [hrs]
    rw [interimUtility_withLotteries_self hzero, interimUtility_withLotteries,
      interimUtility_finDistBeliefs, interimUtility_finDistBeliefs]
    have hle := FinDist.expect_mono (condBelief d i s) _ _
      fun θo ↦ (hgain i s r θo).trans_eq (add_comm _ V)
    rw [FinDist.expect_const_add] at hle
    linarith [hK i r s (Ne.symm hrs)]

omit [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)] in
/-- Lotteries with zero conditional mean at every type leave expected revenue unchanged. -/
theorem expect_revenue_withLotteries {K : ℝ} {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) :
    d.expect (withLotteries M K ℓ).revenue = d.expect M.revenue := by
  have hlot (i : I) : d.expect (fun θ ↦ ℓ i (θ i) (drop i θ)) = 0 := by
    rw [expect_eq_sum_marginalD_mul_expect d i]
    simp only [insert_self, drop_insert, hzero, mul_zero, Finset.sum_const_zero]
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
def valueBound (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O) : ℝ :=
  ∑ i, ∑ θ, ∑ r, |E.value i θ (f r)|

omit [∀ i, DecidableEq (Θ i)] in
/-- Every value of a selected outcome is bounded by `valueBound`. -/
theorem abs_value_le_valueBound (E : QuasilinearEnvironment I Θ O) (f : Profile Θ → O)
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

/-- Full extraction for an arbitrary outcome rule. Under convex independence, the outcome rule
`f` can be paired with transfers that make it Bayesian incentive compatible under the finite-prior
beliefs, give every type zero interim utility, and collect the expected total value of `f` as
expected revenue. Values may be interdependent. -/
theorem exists_fullSurplusExtraction_of_outcome (E : QuasilinearEnvironment I Θ O)
    {d : FinDist (Profile Θ)} (h : IsConvexlyIndependent d) (f : Profile Θ → O) :
    ∃ M : DirectMechanism I Θ O, M.outcome = f ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (f θ)) := by
  choose ℓ hzero hpos using exists_separating_lottery h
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
    · exact div_nonneg hV (hpos i r s hsr).le
    · exact le_rfl
  have hK (i : I) (r s : Θ i) (hsr : s ≠ r) : V ≤ K * (condBelief d i s).expect (ℓ i r) := by
    have hm := hpos i r s hsr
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

/-- Crémer–McLean full surplus extraction with finitely many outcomes. Under convex independence
there is a mechanism that maximizes total value at every profile, is Bayesian incentive compatible
under the finite-prior beliefs, gives every type zero interim utility, and has expected revenue
equal to expected total value. -/
theorem exists_fullSurplusExtraction [Finite O] [Nonempty O] (E : QuasilinearEnvironment I Θ O)
    {d : FinDist (Profile Θ)} (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ O,
      IsTotalValueMaximizingOn E M Set.univ ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (M.outcome θ)) := by
  choose f hf using fun θ : Profile Θ ↦ Finite.exists_max (E.totalValue θ)
  obtain ⟨M, rfl, hbic, hzero, hrev⟩ := exists_fullSurplusExtraction_of_outcome E h f
  refine ⟨M, ?_, hbic, hzero, hrev⟩
  rw [isTotalValueMaximizingOn_iff]
  exact fun θ ↦ ⟨Set.mem_univ _, fun o _ ↦ hf θ o⟩

/-- Crémer–McLean for one indivisible object with interdependent values. Under convex
independence, the object can be given to a highest-value agent with transfers that make the
mechanism Bayesian incentive compatible, leave every type zero interim utility, and collect the
expected highest value as revenue. -/
theorem exists_fullSurplusExtraction_singleObject [Nonempty I] (w : (i : I) → Profile Θ → ℝ)
    {d : FinDist (Profile Θ)} (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ I,
      (∀ θ j, w j θ ≤ w (M.outcome θ) θ) ∧
      IsBIC (QuasilinearEnvironment.singleObject w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.singleObject w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ w (M.outcome θ) θ) := by
  obtain ⟨M, hmax, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction (QuasilinearEnvironment.singleObject w) h
  refine ⟨M, fun θ j ↦ ?_, hbic, hzero, ?_⟩
  · have hle := hmax.totalValue_le θ (Set.mem_univ j)
    rwa [QuasilinearEnvironment.totalValue_singleObject,
      QuasilinearEnvironment.totalValue_singleObject] at hle
  · rw [hrev]
    simp only [QuasilinearEnvironment.totalValue_singleObject]

/-- Crémer–McLean for one indivisible object that the seller may keep, with interdependent and
possibly negative values. Under convex independence, the object goes to a highest-value agent
when the highest value is positive and is kept when it is negative; when it is zero, either
outcome is efficient and the theorem allows both. The transfers make the mechanism Bayesian
incentive compatible, leave every type zero interim utility, and collect the expected efficient
surplus as revenue. -/
theorem exists_fullSurplusExtraction_optionalSale (w : (i : I) → Profile Θ → ℝ)
    {d : FinDist (Profile Θ)} (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ (Option I),
      IsTotalValueMaximizingOn (QuasilinearEnvironment.optionalSale w) M Set.univ ∧
      (∀ θ, 0 ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      (∀ θ j, w j θ ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      IsBIC (QuasilinearEnvironment.optionalSale w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.optionalSale w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ (M.outcome θ).elim 0 (w · θ)) := by
  obtain ⟨M, hmax, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction (QuasilinearEnvironment.optionalSale w) h
  have hle : ∀ θ o, (QuasilinearEnvironment.optionalSale w).totalValue θ o ≤
      (QuasilinearEnvironment.optionalSale w).totalValue θ (M.outcome θ) :=
    fun θ o ↦ hmax.totalValue_le θ (Set.mem_univ o)
  simp only [QuasilinearEnvironment.totalValue_optionalSale] at hle
  refine ⟨M, hmax, fun θ ↦ hle θ none, fun θ j ↦ hle θ (some j), hbic, hzero, ?_⟩
  rw [hrev]
  simp only [QuasilinearEnvironment.totalValue_optionalSale]

end Extraction

end DirectMechanism.Quasilinear

end MathEconLib.Mechanism
