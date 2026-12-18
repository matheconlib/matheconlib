/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism

/-!
# Crémer–McLean full surplus extraction checks

Signature pins for centered separation, the finite-prior conditional beliefs, convex
independence, separating lotteries, the lottery mechanism and the full surplus extraction
theorems. The public statements assume positive type marginals but not a full-support prior,
nonnegative values or nonempty agents, except that the mandatory-sale corollary needs an agent to
receive the object.
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.FullSurplusExtraction

section Signatures

variable {I : Type*} [Fintype I] [DecidableEq I] {Θ : I → Type*}
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

example (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) (θo : OpponentProfile Θ i) :
    d.marginalD i s * condBelief d i s θo = d (insert i s θo) :=
  marginalD_mul_condBelief d i s θo

example {T J : Type*} [Fintype T] [Fintype J] (β : T → FinDist J) (p : FinDist J) :
    ¬ FiniteMixture.IsMixture (fun t ↦ (β t).pmf) p.pmf ↔
      ∃ ℓ : J → ℝ, p.expect ℓ = 0 ∧ ∀ t, 0 < (β t).expect ℓ :=
  FiniteMixture.not_isMixture_iff_exists_centered β p

example {T J : Type*} [Fintype T] [DecidableEq T] (v : T → J → ℝ) (s : T) :
    ¬ FiniteMixture.IsMixture (fun t : {t // t ≠ s} ↦ v t) (v s) ↔
      v s ∉ convexHull ℝ (v '' {t | t ≠ s}) :=
  FiniteMixture.not_isMixture_iff_notMem_convexHull v s

example {T J : Type*} [Fintype T] [DecidableEq T] (v : T → J → ℝ) :
    (∀ s, ¬ FiniteMixture.IsMixture (fun t : {t // t ≠ s} ↦ v t) (v s)) ↔
      ConvexIndependent ℝ v :=
  FiniteMixture.forall_not_isMixture_iff_convexIndependent v

example {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] (β : T → FinDist J) (s : T)
    (h : ¬ FiniteMixture.IsMixture (fun t : {t // t ≠ s} ↦ (β t).pmf) (β s).pmf) :
    ∃ ℓ : J → ℝ, (β s).expect ℓ = 0 ∧ ∀ t ≠ s, 0 < (β t).expect ℓ :=
  FinDist.exists_separating_lottery β s h

example (d : FinDist (∀ j, Θ j)) :
    IsConvexlyIndependent d ↔
      ∀ i, ConvexIndependent ℝ (fun s : Θ i ↦ fun θo ↦ d.condProbD i s (insert i s θo)) :=
  isConvexlyIndependent_iff_convexIndependent d

example {d : FinDist (∀ j, Θ j)} (hpos : ∀ i s, 0 < d.marginalD i s)
    (h : IsConvexlyIndependent d) (i : I) (s : Θ i) :
    ∃ ℓ : OpponentProfile Θ i → ℝ, (condBelief d i s).expect ℓ = 0 ∧
      ∀ t ≠ s, 0 < (condBelief d i t).expect ℓ :=
  exists_separating_lottery hpos h i s

example (p : ∀ j, FinDist (Θ j)) (i : I) (s : Θ i) :
    (FinDist.productD p).marginalD i s = p i s :=
  marginalD_productD p i s

example {d : FinDist (∀ j, Θ j)} {i : I} {s t : Θ i} (hst : t ≠ s) (hs : 0 < d.marginalD i s)
    (ht : 0 < d.marginalD i t) (h : condBelief d i s = condBelief d i t) :
    ¬ IsConvexlyIndependent d :=
  not_isConvexlyIndependent_of_condBelief_eq hst hs ht h

/-- Under a product prior every own type, including a null type, has the opponent law as its
conditional belief. -/
example (p : ∀ j, FinDist (Θ j)) (i : I) (s : Θ i) :
    condBelief (FinDist.productD p) i s = opponentLaw (FinDist.productD p) i :=
  condBelief_productD p i s

example (p : ∀ j, FinDist (Θ j)) {i : I} {s t : Θ i} (hst : t ≠ s) (hs : 0 < p i s)
    (ht : 0 < p i t) :
    ¬ IsConvexlyIndependent (FinDist.productD p) :=
  not_isConvexlyIndependent_productD p hst hs ht

variable [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]

example (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) (hs : 0 < d.marginalD i s)
    (θo : OpponentProfile Θ i) :
    (finDistBeliefs d).opponents i s {θo} = ENNReal.ofReal (d.condProbD i s (insert i s θo)) :=
  finDistBeliefs_opponents_apply_of_pos d i s hs θo

variable {O : Type*} (E : QuasilinearEnvironment I Θ O)

example (M : DirectMechanism I Θ O) (K : ℝ) (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) (i : I)
    (θ : Profile Θ) (s : Θ i) (θo : OpponentProfile Θ i) :
    E.utility (withLotteries M K ℓ) i θ (insert i s θo) =
      E.utility M i θ (insert i s θo) - K * ℓ i s θo :=
  utility_withLotteries E M K ℓ i θ s θo

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) (i : I) (s r : Θ i) :
    interimUtility E M d.toMeasure (finDistBeliefs d) i s r =
      (condBelief d i s).expect (fun θo ↦ E.utility M i (insert i s θo) (insert i r θo)) :=
  interimUtility_finDistBeliefs (E := E) (M := M) (d := d) i s r

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) (K : ℝ)
    (ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ) (i : I) (s r : Θ i) :
    interimUtility E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) i s r =
      interimUtility E M d.toMeasure (finDistBeliefs d) i s r -
        K * (condBelief d i s).expect (ℓ i r) :=
  interimUtility_withLotteries (E := E) (M := M) (d := d) K ℓ i s r

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) {K : ℝ}
    {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) :
    IsBIC E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) ↔
      ∀ i (s r : Θ i), s ≠ r →
        interimUtility E M d.toMeasure (finDistBeliefs d) i s r -
          interimUtility E M d.toMeasure (finDistBeliefs d) i s s ≤
            K * (condBelief d i s).expect (ℓ i r) :=
  isBIC_withLotteries_iff hzero

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) {K V : ℝ}
    {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hgain : ∀ i (s r : Θ i) (θo : OpponentProfile Θ i),
      E.utility M i (insert i s θo) (insert i r θo) ≤
        E.utility M i (insert i s θo) (insert i s θo) + V)
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0)
    (hK : ∀ i (r s : Θ i), s ≠ r → V ≤ K * (condBelief d i s).expect (ℓ i r)) :
    IsBIC E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) :=
  isBIC_withLotteries hgain hzero hK

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) {K : ℝ}
    {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) (i : I) (s : Θ i) :
    interimUtility E (withLotteries M K ℓ) d.toMeasure (finDistBeliefs d) i s s =
      interimUtility E M d.toMeasure (finDistBeliefs d) i s s :=
  interimUtility_withLotteries_self hzero i s

example (M : DirectMechanism I Θ O) (d : FinDist (∀ j, Θ j)) {K : ℝ}
    {ℓ : ∀ i, Θ i → OpponentProfile Θ i → ℝ}
    (hzero : ∀ i s, (condBelief d i s).expect (ℓ i s) = 0) :
    d.expect (withLotteries M K ℓ).revenue = d.expect M.revenue :=
  expect_revenue_withLotteries hzero

example (f : Profile Θ → O) (i : I) (θ : Profile Θ) :
    E.utility (chargeReportedValue E f) i θ θ = 0 :=
  utility_chargeReportedValue_self E f i θ

example (f : Profile Θ → O) (θ : Profile Θ) :
    (chargeReportedValue E f).revenue θ = E.totalValue θ (f θ) :=
  revenue_chargeReportedValue E f θ

example {d : FinDist (∀ j, Θ j)} (hpos : ∀ i s, 0 < d.marginalD i s)
    (h : IsConvexlyIndependent d) (f : Profile Θ → O) :
    ∃ M : DirectMechanism I Θ O, M.outcome = f ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (f θ)) :=
  exists_fullSurplusExtraction_of_outcome E hpos h f

example {d : FinDist (∀ j, Θ j)} (hpos : ∀ i s, 0 < d.marginalD i s)
    (h : IsConvexlyIndependent d) {F : Set O} {f : Profile Θ → O}
    (hf : ∀ θ, f θ ∈ MathEconLib.Choice.ChoiceFunction.ofValue (E.totalValue θ) F) :
    ∃ M : DirectMechanism I Θ O, M.outcome = f ∧
      DirectMechanism.IsTotalValueMaximizingOn E M F ∧
      IsBIC E M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility E M d.toMeasure (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ E.totalValue θ (f θ)) :=
  exists_fullSurplusExtraction E hpos h hf

example (w : (i : I) → Profile Θ → ℝ) (θ : Profile Θ) (o : Option I) :
    (QuasilinearEnvironment.optionalSale w).totalValue θ o = o.elim 0 (w · θ) :=
  QuasilinearEnvironment.totalValue_optionalSale w θ o

example (w : (i : I) → Profile Θ → ℝ) {d : FinDist (∀ j, Θ j)}
    (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ (Option I),
      DirectMechanism.IsTotalValueMaximizingOn (QuasilinearEnvironment.optionalSale w) M
        Set.univ ∧
      (∀ θ, 0 ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      (∀ θ j, w j θ ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      IsBIC (QuasilinearEnvironment.optionalSale w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.optionalSale w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ (M.outcome θ).elim 0 (w · θ)) :=
  exists_fullSurplusExtraction_optionalSale w hpos h

example [Nonempty I] (w : (i : I) → Profile Θ → ℝ) {d : FinDist (∀ j, Θ j)}
    (hpos : ∀ i s, 0 < d.marginalD i s) (h : IsConvexlyIndependent d) :
    ∃ M : DirectMechanism I Θ (Option I),
      DirectMechanism.IsTotalValueMaximizingOn (QuasilinearEnvironment.optionalSale w) M
        (Set.range some) ∧
      (∀ θ j, w j θ ≤ (M.outcome θ).elim 0 (w · θ)) ∧
      IsBIC (QuasilinearEnvironment.optionalSale w) M d.toMeasure (finDistBeliefs d) ∧
      (∀ i s, interimUtility (QuasilinearEnvironment.optionalSale w) M d.toMeasure
        (finDistBeliefs d) i s s = 0) ∧
      d.expect M.revenue = d.expect (fun θ ↦ (M.outcome θ).elim 0 (w · θ)) :=
  exists_fullSurplusExtraction_mandatorySale w hpos h

end Signatures

end MathEconLibTest.Mechanism.FullSurplusExtraction
