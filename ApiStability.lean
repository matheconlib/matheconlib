/-
Copyright (c) 2026 Daniel Lyng, Bo Cowgill, Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Bo Cowgill, Ruiz Chen
-/
import MathEconLib

/-!
# API stability pins

This file pins the **exact statements** of the library's core theorems and definitions. Each
`example` below restates a public declaration's full type and proves it by the declaration itself,
so this file compiles if and only if every pinned statement is unchanged (binder *names* are free
to differ; the hypotheses, conclusion, and implicitness are locked).

**The rule**: if your change turns this file red, the change alters a public statement — an added
hypothesis, a changed conclusion, a renamed or deleted declaration. Per `CONTRIBUTING.md` that
needs a design discussion first: open an issue and get agreement before changing the statement. Do
**not** silently edit the pin to make it pass.

The file lives at the repository root (outside `MathEconLib/`) so that `lake exe mk_all` never
touches it, and is built as its own `lean_lib` (`ApiStability`), listed in `defaultTargets` so a
plain `lake build` checks it. (It is deliberately a non-`module` file: it imports the
mk_all-generated root `MathEconLib`, which is itself a plain import list.)
-/

open MeasureTheory ProbabilityTheory
open MathEconLib.Mechanism.Auctions

universe u v w uI uA uB uC uΘ uO

/-! ## Mechanism core — carriers, report maps, and transfer signs -/

section MechanismCore

open MathEconLib.Mechanism

-- Mechanisms allow agent-specific actions and an independent outcome universe.
example : (I : Type uI) → (I → Type uA) → Type uO → Type (max uI uA uO) :=
  @MathEconLib.Mechanism

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO},
    (Profile A → O) → ((i : I) → Profile A → ℝ) → MathEconLib.Mechanism I A O :=
  @MathEconLib.Mechanism.mk

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO},
    MathEconLib.Mechanism I A O → Profile A → O :=
  @MathEconLib.Mechanism.outcome

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO},
    MathEconLib.Mechanism I A O → (i : I) → Profile A → ℝ :=
  @MathEconLib.Mechanism.transfer

example : (I : Type uI) → (I → Type uΘ) → Type uO → Type (max uI uΘ uO) :=
  @DirectMechanism

-- Payments are amounts paid by agents; transfers are amounts received by agents.
example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO},
    MathEconLib.Mechanism I A O → (i : I) → Profile A → ℝ :=
  @payment

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO}
    (M : MathEconLib.Mechanism I A O) (i : I) (a : Profile A),
    M.payment i a = -M.transfer i a :=
  @payment_eq_neg_transfer

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO},
    MathEconLib.Mechanism I A O → [Fintype I] → Profile A → ℝ :=
  @revenue

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO}
    (M : MathEconLib.Mechanism I A O) [Fintype I] (a : Profile A),
    M.revenue a = -∑ i, M.transfer i a :=
  @revenue_eq_neg_sum_transfer

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO}
    (M : MathEconLib.Mechanism I A O) [Fintype I] (a : Profile A),
    M.revenue a = ∑ i, M.payment i a :=
  @revenue_eq_sum_payment

-- Report maps preserve outcomes and transfers and compose pointwise.
example : ∀ {I : Type uI} {A : I → Type uA} {B : I → Type uB} {O : Type uO},
    MathEconLib.Mechanism I A O → (∀ i, B i → A i) → MathEconLib.Mechanism I B O :=
  @comap

example : ∀ {I : Type uI} {A : I → Type uA} {B : I → Type uB} {O : Type uO}
    (M : MathEconLib.Mechanism I A O) (σ : ∀ i, B i → A i) (b : Profile B),
    (M.comap σ).outcome b = M.outcome (fun i => σ i (b i)) :=
  @outcome_comap

example : ∀ {I : Type uI} {A : I → Type uA} {B : I → Type uB} {O : Type uO}
    (M : MathEconLib.Mechanism I A O) (σ : ∀ i, B i → A i) (i : I) (b : Profile B),
    (M.comap σ).transfer i b = M.transfer i (fun j => σ j (b j)) :=
  @transfer_comap

example : ∀ {I : Type uI} {A : I → Type uA} {O : Type uO}
    (M : MathEconLib.Mechanism I A O), M.comap (fun _ => id) = M :=
  @comap_id

example : ∀ {I : Type uI} {A : I → Type uA} {B : I → Type uB} {C : I → Type uC}
    {O : Type uO} (M : MathEconLib.Mechanism I A O)
    (σ : ∀ i, B i → A i) (τ : ∀ i, C i → B i),
    (M.comap σ).comap τ = M.comap (fun i => σ i ∘ τ i) :=
  @comap_comp

-- Values use true types, independently of the mechanism's action spaces.
example : (I : Type uI) → (I → Type uΘ) → Type uO → Type (max uI uΘ uO) :=
  @QuasilinearEnvironment

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {O : Type uO},
    ((i : I) → Profile Θ → O → ℝ) → QuasilinearEnvironment I Θ O :=
  @QuasilinearEnvironment.mk

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {O : Type uO},
    QuasilinearEnvironment I Θ O → (i : I) → Profile Θ → O → ℝ :=
  @QuasilinearEnvironment.value

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {O : Type uO},
    ((i : I) → Θ i → O → ℝ) → QuasilinearEnvironment I Θ O :=
  @QuasilinearEnvironment.ofPrivate

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {O : Type uO}
    (v : (i : I) → Θ i → O → ℝ), (QuasilinearEnvironment.ofPrivate v).IsPrivateValues :=
  @QuasilinearEnvironment.isPrivateValues_ofPrivate

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {A : I → Type uA} {O : Type uO},
    QuasilinearEnvironment I Θ O → MathEconLib.Mechanism I A O →
      (i : I) → Profile Θ → Profile A → ℝ :=
  @QuasilinearEnvironment.utility

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {A : I → Type uA} {O : Type uO}
    (E : QuasilinearEnvironment I Θ O) (M : MathEconLib.Mechanism I A O)
    (i : I) (θ : Profile Θ) (a : Profile A),
    E.utility M i θ a = E.value i θ (M.outcome a) + M.transfer i a :=
  @QuasilinearEnvironment.utility_eq_value_add_transfer

example : ∀ {I : Type uI} {Θ : I → Type uΘ} {A : I → Type uA} {O : Type uO}
    (E : QuasilinearEnvironment I Θ O) (M : MathEconLib.Mechanism I A O)
    (i : I) (θ : Profile Θ) (a : Profile A),
    E.utility M i θ a = E.value i θ (M.outcome a) - M.payment i a :=
  @QuasilinearEnvironment.utility_eq_value_sub_payment

end MechanismCore

/-! ## MathEconLib.BidderProblem — envelope theorem and Myerson lemmas -/

-- Envelope theorem, integral representation: U(v) = U(low) + ∫ q
example : ∀ (B : MathEconLib.BidderProblem) [B.HasEnvelopeIC],
    ∀ v ∈ B.typeInterval, B.U v = B.U B.lowestType + ∫ (w : ℝ) in B.lowestType..v, B.q w :=
  @MathEconLib.BidderProblem.integral_rep

-- Envelope theorem: interim utility is 1-Lipschitz on the type interval
example : ∀ (B : MathEconLib.BidderProblem) [B.HasEnvelopeIC],
    LipschitzOnWith 1 B.U B.typeInterval :=
  @MathEconLib.BidderProblem.lipschitz

-- Envelope theorem: interim winning probability is monotone
example : ∀ (B : MathEconLib.BidderProblem) [B.HasEnvelopeIC], MonotoneOn B.q B.typeInterval :=
  @MathEconLib.BidderProblem.q_monotoneOn

-- Envelope theorem: interim utility has derivative q almost everywhere on the type interval.
example : ∀ (B : MathEconLib.BidderProblem) [B.HasEnvelopeIC],
    ∀ᵐ s ∂volume.restrict B.typeInterval, HasDerivAt B.U (B.q s) s :=
  @MathEconLib.BidderProblem.aeDifferentiable

-- Myerson payment identity: cost(strategy(s)) = s·q(s) − U(low) − ∫ q
example : ∀ (B : MathEconLib.BidderProblem) [B.HasTypeDeviationIC],
    ∀ s ∈ B.typeInterval,
      B.cost (B.strategy s)
        = s * B.q s - B.U B.lowestType - ∫ (ψ : ℝ) in B.lowestType..s, B.q ψ :=
  @MathEconLib.BidderProblem.payment_identity

-- Myerson payment uniqueness: same q and U(low) force the same payments
example : ∀ (B : MathEconLib.BidderProblem) [B.HasTypeDeviationIC],
    ∀ (B₂ : MathEconLib.BidderProblem) [B₂.HasTypeDeviationIC],
      B.lowestType = B₂.lowestType → B.highestType = B₂.highestType → B.q = B₂.q →
        B.U B.lowestType = B₂.U B₂.lowestType →
          ∀ s ∈ B.typeInterval, B.cost (B.strategy s) = B₂.cost (B₂.strategy s) :=
  @MathEconLib.BidderProblem.payment_unique

-- Myerson sufficiency: monotone q + payment identity ⇒ type-deviation IC
example : ∀ (B : MathEconLib.BidderProblem),
    MonotoneOn B.q B.typeInterval →
      (∀ s ∈ B.typeInterval,
        B.cost (B.strategy s)
          = s * B.q s - B.U B.lowestType - ∫ (ψ : ℝ) in B.lowestType..s, B.q ψ) →
        B.HasTypeDeviationIC :=
  @MathEconLib.BidderProblem.typeDeviationIC_of_monotone_q

/-! ## MathEconLib.Auction — payment and revenue equivalence -/

-- Atomlessness applies to the marginal type distribution of each bidder.
example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n) [A.HasAtomlessTypes] :
    ∀ i, NullSingletonClass (Measure.map (A.θ i) volume) :=
  MathEconLib.Auction.HasAtomlessTypes.θ_noAtoms

-- Auction BIC specializes quasilinear conditional IC, with no IPV hypothesis.
example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n)
    (B : MathEconLib.GameTheory.BayesianPrior.ConditionalBeliefs A.typeLaw) :
    A.BIC B = MathEconLib.Mechanism.DirectMechanism.Quasilinear.IsBICOn
      (MathEconLib.Auction.valuationEnvironment n) A.rules A.typeLaw B A.interval := rfl

-- IPV specializes the same general predicate to constant opponent beliefs.
example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n) [A.IsIPV]
    [h : MathEconLib.Auction.IPV.BIC A] : A.BIC A.independentBeliefs := h.conditional_bic

-- Revenue is realized revenue under the joint prior, including correlated type laws.
example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n) :
    A.expectedRevenue = ∫ ω, A.rules.revenue (A.θ · ω) := rfl

-- Truthful opponents give winning probability F(s)^(n−1) under strict-highest-bid allocation.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n)
    [A.HasIndependentTypes] [A.HasIdenticalTypes] [A.HasAtomlessTypes]
    (_ : UsesStrictHighestBidAllocation A.rules (fun o i ↦ o i)) (i : Fin n) (s : ℝ),
    A.q i s = A.commonCDF s ^ (n - 1) :=
  @MathEconLib.Auction.q_eq_pow

-- Strict monotonicity retains density, regularity, and universal IC over nonnegative bids.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n) [A.HasIdenticalTypes]
    [A.HasPosDensity] [n.AtLeastTwo] [A.HasIndependentTypes] [A.HasBoundedTypes]
    [A.HasAtomlessTypes] (halloc : IsUnitIntervalAllocation A.rules (fun o i ↦ o i))
    (_ : UsesStrictHighestBidAllocation A.rules (fun o i ↦ o i))
    {σ : ℝ → ℝ} (_ : Measurable σ) (i : Fin n) (_ : 0 ≤ A.lowestType)
    (_ : (A.toBidderProblem halloc σ i).IsRegular)
    (_ : (A.toBidderProblem halloc σ i).HasUniversalIC (Set.Ici 0)),
    StrictMonoOn σ (Set.Icc A.lowestType A.highestType) :=
  @MathEconLib.Auction.strictMonotonicity

-- Payment equivalence: two BIC auctions with matching q and boundary utility pay alike
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n) {Ω₂ : Type} [MeasureSpace Ω₂]
    [IsProbabilityMeasure (volume : Measure Ω₂)] (A₂ : MathEconLib.Auction Ω₂ n)
    (_ : IsUnitIntervalAllocation A.rules (fun o i => o i))
    (_ : IsUnitIntervalAllocation A₂.rules (fun o i => o i)) [A.IsIPV] [A₂.IsIPV]
    [MathEconLib.Auction.IPV.BIC A] [MathEconLib.Auction.IPV.BIC A₂] (i j : Fin n),
    A.θmin i = A₂.θmin j → A.θmax i = A₂.θmax j → A.q i = A₂.q j →
      A.U i (A.θmin i) = A₂.U j (A₂.θmin j) →
        ∀ {s : ℝ}, s ∈ A.interval i → A.p i s = A₂.p j s :=
  @MathEconLib.Auction.payment_equivalence

-- Revenue equivalence now requires measurable rules and integrable realized payments.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [n.AtLeastTwo] (A : MathEconLib.Auction Ω n) [A.IsSymmetricIPV]
    {Ω₂ : Type} [MeasureSpace Ω₂] [IsProbabilityMeasure (volume : Measure Ω₂)]
    (A₂ : MathEconLib.Auction Ω₂ n) [A₂.IsSymmetricIPV]
    (_ : IsUnitIntervalAllocation A.rules (fun o i => o i))
    (_ : IsUnitIntervalAllocation A₂.rules (fun o i => o i)),
    (∀ i : Fin n, A.q i = A₂.q i) →
      A.lowestType = A₂.lowestType →
        A.highestType = A₂.highestType →
          (∀ i : Fin n, IdentDistrib (A.θ i) (A₂.θ i) volume volume) →
            ∀ [MathEconLib.Auction.IPV.BIC A] [MathEconLib.Auction.IPV.BIC A₂]
              [A.HasZeroLowestTypeUtility] [A₂.HasZeroLowestTypeUtility],
              (∀ i : Fin n, Measurable (A₂.p i)) →
                (∀ i : Fin n, Measurable (A.rules.payment i)) →
                  (∀ i : Fin n, Measurable (A₂.rules.payment i)) →
                    (∀ i : Fin n, Integrable (fun ω => A.rules.payment i (A.θ · ω)) volume) →
                      (∀ i : Fin n, Integrable (fun ω => A₂.rules.payment i (A₂.θ · ω)) volume) →
                        A.expectedRevenue = A₂.expectedRevenue :=
  @MathEconLib.Auction.revenue_equivalence

-- Strict-highest-bid allocation already supplies the unit-interval allocation bound.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [n.AtLeastTwo] (A : MathEconLib.Auction Ω n) [A.IsSymmetricIPV]
    (_ : UsesStrictHighestBidAllocation A.rules (fun o i => o i))
    [MathEconLib.Auction.IPV.BIC A] [A.HasZeroLowestTypeUtility] (i : Fin n) {s : ℝ},
    s ∈ A.interval i →
      A.p i s = s * A.commonCDF s ^ (n - 1) -
        ∫ ψ in A.lowestType..s, A.commonCDF ψ ^ (n - 1) :=
  @MathEconLib.Auction.payment_formula_strictHighestBid

-- Expected revenue = expected second-highest value for strict-highest-bid auctions
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [n.AtLeastTwo] (A : MathEconLib.Auction Ω n) [A.IsSymmetricIPV]
    (_ : UsesStrictHighestBidAllocation A.rules (fun o i => o i))
    [MathEconLib.Auction.IPV.BIC A] [A.HasZeroLowestTypeUtility]
    (_ : ∀ i, Measurable (A.rules.payment i))
    (_ : ∀ i, Integrable (fun ω => A.rules.payment i (A.θ · ω)) volume),
    A.expectedRevenue = ∫ (a : Ω), A.S₂ a :=
  @MathEconLib.Auction.total_revenue

-- Zero lowest-type utility pins interim payments down to the allocation integral.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n) [A.HasIdenticalTypes]
    (_ : IsUnitIntervalAllocation A.rules (fun o i => o i))
    [A.IsIPV] [MathEconLib.Auction.IPV.BIC A] [A.HasZeroLowestTypeUtility]
    (i : Fin n) {s : ℝ}, s ∈ A.interval i →
      A.p i s = s * A.q i s - ∫ ψ in A.lowestType..s, A.q i ψ :=
  @MathEconLib.Auction.payment_eq_allocation_integral

-- Normalized payment uniqueness compares a single bidder's allocation across two auctions.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n) [A.HasIdenticalTypes]
    {Ω₂ : Type} [MeasureSpace Ω₂] [IsProbabilityMeasure (volume : Measure Ω₂)]
    (A₂ : MathEconLib.Auction Ω₂ n) [A₂.HasIdenticalTypes]
    [A.IsIPV] [MathEconLib.Auction.IPV.BIC A] [A₂.IsIPV] [MathEconLib.Auction.IPV.BIC A₂]
    [A.HasZeroLowestTypeUtility] [A₂.HasZeroLowestTypeUtility] (i : Fin n)
    (_ : IsUnitIntervalAllocation A.rules (fun o i => o i))
    (_ : IsUnitIntervalAllocation A₂.rules (fun o i => o i)),
    A.q i = A₂.q i → A.lowestType = A₂.lowestType → A.highestType = A₂.highestType →
      ∀ {s : ℝ}, s ∈ A.interval i → A.p i s = A₂.p i s :=
  @MathEconLib.Auction.payment_determined_by_allocation

-- Expected interim payments agree; integrability is assumed on the second space only.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n) [A.HasIdenticalTypes]
    {Ω₂ : Type} [MeasureSpace Ω₂] [IsProbabilityMeasure (volume : Measure Ω₂)]
    (A₂ : MathEconLib.Auction Ω₂ n) [A₂.HasIdenticalTypes] [A.HasBoundedTypes]
    [A.IsIPV] [MathEconLib.Auction.IPV.BIC A] [A₂.IsIPV] [MathEconLib.Auction.IPV.BIC A₂]
    [A.HasZeroLowestTypeUtility] [A₂.HasZeroLowestTypeUtility] (i : Fin n)
    (_ : IsUnitIntervalAllocation A.rules (fun o i => o i))
    (_ : IsUnitIntervalAllocation A₂.rules (fun o i => o i)),
    A.q i = A₂.q i → A.lowestType = A₂.lowestType → A.highestType = A₂.highestType →
      IdentDistrib (A.θ i) (A₂.θ i) volume volume → Measurable (A₂.p i) →
        Integrable (fun ω => A₂.p i (A₂.θ i ω)) volume →
          Integrable (fun ω => A.p i (A.θ i ω)) volume ∧
            ∫ ω, A.p i (A.θ i ω) = ∫ ω, A₂.p i (A₂.θ i ω) :=
  @MathEconLib.Auction.expected_payment_determined_by_allocation

/-! ### First-and-second-pay auctions -/

-- The canonical first-and-second-pay mechanism meets its specification.
example : ∀ {n : ℕ},
    FirstAndSecondPay.IsFirstAndSecondPay (FirstAndSecondPay.firstAndSecondPay n) :=
  @FirstAndSecondPay.firstAndSecondPay_spec

-- On a tie-free profile the seller collects exactly the top two bids.
example : ∀ {n : ℕ} {b : Fin n → ℝ} (M : MathEconLib.Mechanism (Fin n) (fun _ => ℝ) (Fin n → ℝ)),
    FirstAndSecondPay.IsFirstAndSecondPay M → ∀ [Nontrivial (Fin n)]
      (hb : FirstAndSecondPay.NoTies b), ∑ j, M.payment j b = b hb.winner + b hb.runnerUp :=
  @FirstAndSecondPay.NoTies.sum_payment_eq

-- Truthful reporting is not dominant with two private-value bidders.
example : ∀ (M : MathEconLib.Mechanism (Fin 2) (fun _ => ℝ) (Fin 2 → ℝ)),
    FirstAndSecondPay.IsFirstAndSecondPay M →
      ¬MathEconLib.Mechanism.DirectMechanism.IsDSIC (FirstAndSecondPay.privateValues 2) M :=
  @FirstAndSecondPay.not_isDSIC

-- Truthful participation is not ex-post individually rational with zero outside utility.
example : ∀ (M : MathEconLib.Mechanism (Fin 2) (fun _ => ℝ) (Fin 2 → ℝ)),
    FirstAndSecondPay.IsFirstAndSecondPay M →
      ¬MathEconLib.Mechanism.DirectMechanism.IsExPostIR (FirstAndSecondPay.privateValues 2) M :=
  @FirstAndSecondPay.not_isExPostIR

/-! ## Affiliation -/

section Affiliation

-- Own-signal strictness uses the environment's closed bounds; rival profiles are arbitrary.
example : ∀ {n : ℕ} (E : MathEconLib.Auction.Affiliation.SignalValueEnv n)
    (i : Fin n) (X : Fin n → ℝ),
    StrictMonoOn (fun t ↦ E.v i (Function.update X i t)) (Set.Icc E.x_lo E.x_hi) :=
  @MathEconLib.Auction.Affiliation.SignalValueEnv.v_strictMono_own

-- Definition pin: the exact unfolding of `Affiliated`
example {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    MathEconLib.Auction.Affiliation.Affiliated f
      ↔ ∀ x y : Fin n → ℝ, f (x ⊔ y) * f (x ⊓ y) ≥ f x * f y :=
  Iff.rfl

-- Factorized weights are affiliated
example : ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {g : Fin n → ℝ → ℝ},
    MathEconLib.Auction.Affiliation.Factors f g → MathEconLib.Auction.Affiliation.Affiliated f :=
  @MathEconLib.Auction.Affiliation.factors_affiliated

-- Affiliation ⇔ log-supermodularity for positive weights
example : ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ},
    (∀ x : Fin n → ℝ, 0 < f x) →
      (MathEconLib.Auction.Affiliation.Affiliated f ↔
        ∀ x y : Fin n → ℝ,
          Real.log (f x) + Real.log (f y) ≤ Real.log (f (x ⊔ y)) + Real.log (f (x ⊓ y))) :=
  @MathEconLib.Auction.Affiliation.affiliated_iff_logSupermodular

-- FKG-style four-sum inequality for affiliated weights
example : ∀ {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)},
    MathEconLib.Auction.Affiliation.Affiliated f →
      (∀ x ∈ S, 0 < f x) → IsSublattice (S : Set (Fin n → ℝ)) → Monotone g →
        (∀ x ∈ S, 0 ≤ g x) → A ⊆ S → B ⊆ S →
          (∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ B) →
            (∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A) →
              (∑ x ∈ A, g x * f x) * ∑ x ∈ B, f x ≤
                (∑ x ∈ B, g x * f x) * ∑ x ∈ A, f x :=
  @MathEconLib.Auction.Affiliation.sum_mul_sum_le_of_affiliated

-- Conditional expectations increase along the sup/inf ordering of events
example : ∀ {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)},
    MathEconLib.Auction.Affiliation.Affiliated f →
      (∀ x ∈ S, 0 < f x) → IsSublattice (S : Set (Fin n → ℝ)) → Monotone g →
        A ⊆ S → B ⊆ S → A.Nonempty → B.Nonempty →
          (∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ B) →
            (∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A) →
              MathEconLib.Auction.Affiliation.condExpOn f g A ≤
                MathEconLib.Auction.Affiliation.condExpOn f g B :=
  @MathEconLib.Auction.Affiliation.condExpOn_le_condExpOn_of_affiliated

-- The sliced conditional expectation is monotone in the conditioning signal
example : ∀ {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)},
    MathEconLib.Auction.Affiliation.Affiliated f →
      (∀ x ∈ S, 0 < f x) → IsSublattice (S : Set (Fin n → ℝ)) → Monotone g →
        ∀ i : Fin n,
          MonotoneOn (MathEconLib.Auction.Affiliation.condExpSlice f g S i)
            ↑(Finset.image (fun x => x i) S) :=
  @MathEconLib.Auction.Affiliation.monotoneOn_condExpSlice_of_affiliated

-- Winner's curse: conditioning on winning lowers the conditional expectation
example : ∀ {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)},
    MathEconLib.Auction.Affiliation.Affiliated f →
      (∀ x ∈ S, 0 < f x) → IsSublattice (S : Set (Fin n → ℝ)) → Monotone g →
        (∀ x ∈ S, 0 ≤ g x) →
          ∀ (i : Fin n) (t : ℝ),
            (MathEconLib.Auction.Affiliation.winningSlice S i t).Nonempty →
              MathEconLib.Auction.Affiliation.condExpWinningSlice f g S i t
                ≤ MathEconLib.Auction.Affiliation.condExpSlice f g S i t :=
  @MathEconLib.Auction.Affiliation.condExpWinningSlice_le_condExpSlice_of_affiliated

end Affiliation

/-! ## All-purchase auctions -/

-- A monetary specification accepts an independent resale valuation without regularity hypotheses.
example {I : Type} [Fintype I] {O : Type}
    {M : MathEconLib.Mechanism I (fun _ ↦ ℝ) O} {alloc purchases : O → I → ℝ}
    (spec : AllPurchaseSpec M alloc purchases) (φ : ℝ → ℝ) :
    (spec.environment φ).value =
      fun i θ o ↦ θ i * alloc o i + φ (∑ j, purchases o j) * purchases o i := rfl

-- Interim all-purchase adapter pins, pending the shared-analysis replacement in #272.
-- These compatibility pins require explicit access to the raw net-cost auction.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ}, MathEconLib.AllPurchaseBidderModel Ω n → MathEconLib.Auction Ω n :=
  @MathEconLib.AllPurchaseBidderModel.toNetCostAuction

-- Seller receipts are defined by the monetary mechanism under the supplied strategy.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.AllPurchaseBidderModel Ω n) (β : ℝ → ℝ),
    A.expectedSellerRevenue β =
      ∫ ω, A.toMechanism.revenue (fun i ↦ β (A.toNetCostAuction.θ i ω)) := by
  intros
  rfl

example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.AllPurchaseBidderModel Ω n) (β : ℝ → ℝ),
    A.expectedSellerRevenue β =
      A.spec.price * ∫ ω, ∑ i, β (A.toNetCostAuction.θ i ω) :=
  @MathEconLib.AllPurchaseBidderModel.expectedSellerRevenue_eq

-- Bidder net costs retain a distinct, explicitly named API.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.AllPurchaseBidderModel Ω n) (β : ℝ → ℝ),
    A.expectedNetCost β =
      ∫ ω, ∑ i, A.spec.toSpec.netCost A.spec.φ i (fun j ↦ β (A.toNetCostAuction.θ j ω)) := by
  intros
  rfl

-- The auxiliary bidder model keeps net costs for the envelope calculations (#239).
-- Actual seller receipts are supplied by spec.toMechanism.
-- Revenue decomposition keeps every IC, integrability, and boundary-utility hypothesis.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.Auction Ω n) (spec : AllPurchaseBidderSpec A.rules)
    (β : ℝ → ℝ) (c : ℝ),
    A.bundledProfit spec β c =
      ∫ ω, spec.toMechanism.revenue (fun j ↦ β (A.θ j ω)) - c * ∑ j, β (A.θ j ω) :=
  @MathEconLib.Auction.bundledProfit_eq_integral_profit

example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n)
    (spec : AllPurchaseBidderSpec A.rules) [A.HasIdenticalTypes]
    [A.HasIndependentTypes] [A.HasBoundedTypes] [A.HasAtomlessTypes]
    (β : ℝ → ℝ) (_ : Measurable β)
    (_ : StrictMonoOn β (Set.Icc A.lowestType A.highestType))
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).HasTypeDeviationIC)
    (_ : ∀ i, Integrable (fun ω ↦ A.rules.payment i (fun j ↦ β (A.θ j ω))) volume)
    (_ : Integrable (fun ω ↦ A.aggregateBid β ω * spec.φ (A.aggregateBid β ω)) volume)
    (_ : Measurable A.allPayBid)
    (_ : ∀ i, Integrable (fun ω ↦ A.allPayBid (A.θ i ω)) volume)
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).U
      (A.toBidderProblem spec.isUnitIntervalAllocation β i).lowestType =
        A.lowestTypeUtility spec.isUnitIntervalAllocation β),
    A.sellerGrossRevenue spec β =
      n * A.expectedAllPayBid - n * A.lowestTypeUtility spec.isUnitIntervalAllocation β +
        A.expectedEditionValue spec β :=
  @MathEconLib.Auction.revenue_decomposition

-- Boundary form additionally requires zero lowest-type utility.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n)
    (spec : AllPurchaseBidderSpec A.rules) [A.HasIdenticalTypes]
    [A.HasIndependentTypes] [A.HasBoundedTypes] [A.HasAtomlessTypes]
    (β : ℝ → ℝ) (_ : Measurable β)
    (_ : StrictMonoOn β (Set.Icc A.lowestType A.highestType))
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).HasTypeDeviationIC)
    (_ : ∀ i, Integrable (fun ω ↦ A.rules.payment i (fun j ↦ β (A.θ j ω))) volume)
    (_ : Integrable (fun ω ↦ A.aggregateBid β ω * spec.φ (A.aggregateBid β ω)) volume)
    (_ : Measurable A.allPayBid)
    (_ : ∀ i, Integrable (fun ω ↦ A.allPayBid (A.θ i ω)) volume)
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).U
      (A.toBidderProblem spec.isUnitIntervalAllocation β i).lowestType =
        A.lowestTypeUtility spec.isUnitIntervalAllocation β)
    (_ : A.lowestTypeUtility spec.isUnitIntervalAllocation β = 0),
    A.sellerGrossRevenue spec β = n * A.expectedAllPayBid + A.expectedEditionValue spec β :=
  @MathEconLib.Auction.revenue_decomposition_boundary

-- Bundling gain is a profit-difference identity, with no positivity conclusion.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] (A : MathEconLib.Auction Ω n)
    (spec : AllPurchaseBidderSpec A.rules) [A.HasIdenticalTypes]
    [A.HasIndependentTypes] [A.HasBoundedTypes] [A.HasAtomlessTypes]
    (β : ℝ → ℝ) (_ : Measurable β)
    (_ : StrictMonoOn β (Set.Icc A.lowestType A.highestType))
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).HasTypeDeviationIC)
    (_ : ∀ i, Integrable (fun ω ↦ A.rules.payment i (fun j ↦ β (A.θ j ω))) volume)
    (_ : Integrable (fun ω ↦ A.aggregateBid β ω * spec.φ (A.aggregateBid β ω)) volume)
    (_ : Measurable A.allPayBid)
    (_ : ∀ i, Integrable (fun ω ↦ A.allPayBid (A.θ i ω)) volume)
    (_ : ∀ i, (A.toBidderProblem spec.isUnitIntervalAllocation β i).U
      (A.toBidderProblem spec.isUnitIntervalAllocation β i).lowestType =
        A.lowestTypeUtility spec.isUnitIntervalAllocation β)
    (_ : A.lowestTypeUtility spec.isUnitIntervalAllocation β = 0) (c B_ed : ℝ),
    A.bundledProfit spec β c - A.allPayBenchmarkProfit - A.editionsOnlyBenchmarkProfit spec c B_ed =
      A.expectedEditionValue spec β - c * A.expectedAggregateBid β - (spec.price - c) * B_ed :=
  @MathEconLib.Auction.bundling_revenue_gain

-- Algebraic profit formula: maximum and uniqueness over all real prices.
example : ∀ {φbar α c M : ℝ} {n : ℕ}, 0 < α → 1 ≤ n → ∀ p : ℝ,
    MathEconLib.AllPurchase.sellerProfitInterior φbar α c M n p ≤
      MathEconLib.AllPurchase.sellerProfitInterior φbar α c M n
        (MathEconLib.AllPurchase.optimalPriceInterior φbar c α M) :=
  @MathEconLib.AllPurchase.sellerProfitInterior_le_at_optimal

example : ∀ {φbar α c M : ℝ} {n : ℕ}, 0 < α → 1 ≤ n → ∀ p : ℝ,
    (MathEconLib.AllPurchase.sellerProfitInterior φbar α c M n p =
      MathEconLib.AllPurchase.sellerProfitInterior φbar α c M n
        (MathEconLib.AllPurchase.optimalPriceInterior φbar c α M)) ↔
      p = MathEconLib.AllPurchase.optimalPriceInterior φbar c α M :=
  @MathEconLib.AllPurchase.sellerProfitInterior_eq_at_optimal_iff

-- The interior formula is identified with actual profit at the supplied auction's posted price.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] [n.AtLeastTwo] (A : MathEconLib.LinearScarcityAuction Ω n)
    [A.toNetCostAuction.HasIdenticalTypes] [A.toNetCostAuction.HasIndependentTypes]
    [A.toNetCostAuction.HasBoundedTypes] [A.toNetCostAuction.HasAtomlessTypes]
    (β : ℝ → ℝ) (_ : A.IsInteriorRegimeStrategy β 0) (c : ℝ),
    A.toNetCostAuction.bundledProfit A.spec β c =
      MathEconLib.AllPurchase.sellerProfitInterior A.φ_bar A.α_coeff c
        A.toNetCostAuction.expectedSqrtAllPayBid n A.spec.price :=
  @MathEconLib.LinearScarcityAuction.bundledProfit_eq_sellerProfitInterior

-- The price-independent moment and actual expected aggregate quantity use the same hypotheses.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] [n.AtLeastTwo] (A : MathEconLib.LinearScarcityAuction Ω n)
    [A.toNetCostAuction.HasIdenticalTypes] [A.toNetCostAuction.HasIndependentTypes]
    [A.toNetCostAuction.HasBoundedTypes] [A.toNetCostAuction.HasAtomlessTypes]
    (β : ℝ → ℝ) (_ : A.IsInteriorRegimeStrategy β 0),
    A.toNetCostAuction.expectedAggregateBid β =
      MathEconLib.AllPurchase.interiorMeanQuantity A.φ_bar A.α_coeff
        A.toNetCostAuction.expectedSqrtAllPayBid n A.spec.price :=
  @MathEconLib.LinearScarcityAuction.expectedAggregateBid_eq_interiorMeanQuantity

-- Edition-welfare bound and moment identity over supplied real parameters.
example : ∀ φbar c α : ℝ, 0 < α → ∀ B : ℝ,
    MathEconLib.AllPurchase.editionWelfare φbar c α B ≤
      MathEconLib.AllPurchase.firstBestEditionSurplus φbar c α :=
  @MathEconLib.AllPurchase.editionWelfare_le_firstBest

example : ∀ φbar c α EB EB2 : ℝ,
    MathEconLib.AllPurchase.editionWelfare φbar c α EB -
      MathEconLib.AllPurchase.bundledEditionWelfareMoments φbar c α EB EB2 = α * (EB2 - EB ^ 2) :=
  @MathEconLib.AllPurchase.editionWelfare_mean_sub_bundled

-- Auction welfare bridge needs aggregate quantity and its square to be integrable.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.LinearScarcityAuction Ω n) (β : ℝ → ℝ) (c : ℝ),
    Integrable (A.toNetCostAuction.aggregateBid β) volume →
      Integrable (fun ω ↦ (A.toNetCostAuction.aggregateBid β ω) ^ 2) volume →
        A.bundledEditionWelfare β c =
          A.toNetCostAuction.expectedEditionValue A.spec β -
            c * A.toNetCostAuction.expectedAggregateBid β :=
  @MathEconLib.LinearScarcityAuction.bundledEditionWelfare_eq

-- Reusable algebraic welfare-gap identity over supplied values.
-- The economic statement and the signs of the two gaps are pinned or proved separately.
example : ∀ φbar c α B_ed WC : ℝ,
    MathEconLib.AllPurchase.firstBestEditionSurplus φbar c α - WC
      = MathEconLib.AllPurchase.cournotLoss φbar c α B_ed +
        MathEconLib.AllPurchase.contestLoss φbar c α B_ed WC :=
  @MathEconLib.AllPurchase.welfare_decomposition

-- Actual expected edition welfare decomposes at the auction's Cournot
-- benchmark. Square integrability is the only strategy assumption; gap signs are separate.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.LinearScarcityAuction Ω n) (β : ℝ → ℝ) (c : ℝ),
    MemLp (A.toNetCostAuction.aggregateBid β) 2 volume →
      MathEconLib.AllPurchase.firstBestEditionSurplus A.φ_bar c A.α_coeff -
          (∫ ω, A.toNetCostAuction.aggregateBid β ω *
            A.spec.φ (A.toNetCostAuction.aggregateBid β ω) -
            c * A.toNetCostAuction.aggregateBid β ω) =
        MathEconLib.AllPurchase.cournotLoss A.φ_bar c A.α_coeff A.cournotQuantityLinear +
          MathEconLib.AllPurchase.contestLoss A.φ_bar c A.α_coeff A.cournotQuantityLinear
            (A.bundledEditionWelfare β c) :=
  @MathEconLib.LinearScarcityAuction.welfare_decomposition

-- The welfare penalty is the variance of the actual aggregate purchases.
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} (A : MathEconLib.LinearScarcityAuction Ω n) (β : ℝ → ℝ) (c : ℝ),
    MemLp (A.toNetCostAuction.aggregateBid β) 2 volume →
      MathEconLib.AllPurchase.editionWelfare A.φ_bar c A.α_coeff
          (A.toNetCostAuction.expectedAggregateBid β) - A.bundledEditionWelfare β c =
        A.α_coeff * variance (A.toNetCostAuction.aggregateBid β) volume :=
  @MathEconLib.LinearScarcityAuction.editionWelfare_mean_sub_bundled_eq_variance

-- Uniform all-pay bid (Krishna 2010, Example 3.1, rescaled): b^{AP}(v) = (n−1)/n · vⁿ / v̄ⁿ⁻¹
example : ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {n : ℕ} [NeZero n] [n.AtLeastTwo] (A : MathEconLib.Auction Ω n)
    [A.HasIdenticalTypes] (vbar : ℝ),
    0 < vbar → A.lowestType = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) vbar, A.commonCDF t = t / vbar) →
      ∀ v ∈ Set.Icc (0 : ℝ) vbar,
        A.allPayBid v = ((n : ℝ) - 1) / (n : ℝ) * v ^ n / vbar ^ (n - 1) :=
  @MathEconLib.Auction.allPayBid_uniform

/-! ## Game theory -/

open MathEconLib.GameTheory

/-! ### Equilibrium problems and maps -/

section EquilibriumCore

universe uJ uT

example : (I : Type u) → (S : Type v) → (V : Type w) → Type (max u v w) :=
  @EquilibriumProblem.{u, v, w}

example : ∀ {I : Type u} {S : Type v} {V : Type w},
    (I → S → S → Prop) → (I → S → V) → (S → Prop) → EquilibriumProblem I S V :=
  @EquilibriumProblem.mk.{u, v, w}

example : ∀ {I : Type u} {S : Type v} {V : Type w},
    EquilibriumProblem I S V → I → S → S → Prop :=
  @EquilibriumProblem.deviation.{u, v, w}

example : ∀ {I : Type u} {S : Type v} {V : Type w},
    EquilibriumProblem I S V → I → S → V :=
  @EquilibriumProblem.value.{u, v, w}

example : ∀ {I : Type u} {S : Type v} {V : Type w},
    EquilibriumProblem I S V → S → Prop :=
  @EquilibriumProblem.valid.{u, v, w}

example : ∀ {V : Type w} {I : Type u} {S : Type v},
    (I → S → S → Prop) → (I → S → V) → EquilibriumProblem I S V :=
  @EquilibriumProblem.ofDeviation.{u, v, w}

-- The value type is shared. The four index and state types have independent universes.
example : ∀ {V : Type w} {I : Type u} {S : Type v} {J : Type uJ} {T : Type uT},
    EquilibriumProblem I S V → EquilibriumProblem J T V → Type (max u v uJ uT) :=
  @GameMorphism.{u, v, uJ, uT, w}

example : ∀ {V : Type w} {I : Type u} {S : Type v} {J : Type uJ} {T : Type uT},
    EquilibriumProblem I S V → EquilibriumProblem J T V → Type (max u v uJ uT) :=
  @GameComorphism.{u, v, uJ, uT, w}

end EquilibriumCore

/-! ### Strategic games -/

/-- At Nash equilibrium, each unilateral deviation has payoff at most the prescribed payoff. -/
example {ι : Type u} {A : ι → Type v} {V : Type w} [LE V] [DecidableEq ι]
    (G : StrategicGame ι A V) (a : (i : ι) → A i) :
    G.IsNash a ↔ ∀ (i : ι) (s : A i), G.payoff i (Function.update a i s) ≤ G.payoff i a :=
  G.isNash_iff a

/-- Dominance in the strict preorder places every distinct strategy strictly below the incumbent. -/
example {ι : Type u} {A : ι → Type v} {V : Type w} [Preorder V]
    (G : StrategicGame ι A V) (i : ι) (s : G.Strategy i) :
    s.IsStrictOrderDominant ↔ ∀ s' ≠ s, s' < s :=
  Iff.rfl

/-- Strict dominance requires a strict payoff improvement at every opponent profile. -/
example {ι : Type u} {A : ι → Type v} {V : Type w} [LT V] [DecidableEq ι]
    (G : StrategicGame ι A V) (i : ι) (s : G.Strategy i) :
    s.IsStrictlyDominant ↔ ∀ s' ≠ s, ∀ a : (j : ι) → A j,
      G.payoff i (Function.update a i s') < G.payoff i (Function.update a i s) :=
  Iff.rfl

/-- Dominance in the strict preorder implies weak dominance. -/
example : ∀ {ι : Type u} {A : ι → Type v} {V : Type w} [Preorder V]
    {G : StrategicGame ι A V} {i : ι} {s : G.Strategy i},
    s.IsStrictOrderDominant → s.IsDominant :=
  @StrategicGame.Strategy.IsStrictOrderDominant.isDominant

/-- Pointwise strict dominance implies weak dominance. -/
example : ∀ {ι : Type u} {A : ι → Type v} {V : Type w} [Preorder V] [DecidableEq ι]
    {G : StrategicGame ι A V} {i : ι} {s : G.Strategy i},
    s.IsStrictlyDominant → s.IsDominant :=
  @StrategicGame.Strategy.IsStrictlyDominant.isDominant

/-- Pointwise strict dominance implies dominance in the strict preorder when the profile space is
nonempty. -/
example : ∀ {ι : Type u} {A : ι → Type v} {V : Type w} [Preorder V] [DecidableEq ι]
    [Nonempty ((j : ι) → A j)] {G : StrategicGame ι A V} {i : ι} {s : G.Strategy i},
    s.IsStrictlyDominant → s.IsStrictOrderDominant :=
  @StrategicGame.Strategy.IsStrictlyDominant.isStrictOrderDominant

/-- Strictly dominant strategy profiles are strict Nash equilibria. -/
example : ∀ {ι : Type u} {A : ι → Type v} {V : Type w} [LT V] [DecidableEq ι]
    {G : StrategicGame ι A V} {a : (i : ι) → A i},
    (∀ i, StrategicGame.Strategy.IsStrictlyDominant (G := G) (a i)) → G.IsStrictNash a :=
  @StrategicGame.isStrictNash_of_isStrictlyDominant

/-- The raw mixed extension evaluates payoffs by the totalized independent-product integral. -/
example {ι : Type u} {A : ι → Type v} {V : Type w}
    [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Fintype ι] (G : StrategicGame ι A V) (i : ι) (σ : StrategicGame.MixedStrategy A) :
    G.mixedExtension.payoff i σ =
      ∫ a, G.payoff i a ∂Measure.pi (fun j ↦ (σ j : Measure (A j))) :=
  rfl

/-- Mixed Nash includes incumbent integrability and compares only integrable unilateral payoffs. -/
example {ι : Type u} {A : ι → Type v} {V : Type w}
    [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Fintype ι] [DecidableEq ι] [LE V] (G : StrategicGame ι A V)
    (σ : StrategicGame.MixedStrategy A) :
    G.IsMixedNash σ ↔
      (∀ i, Integrable (G.payoff i) (Measure.pi (fun j ↦ (σ j : Measure (A j))))) ∧
      ∀ i τ, Integrable (G.payoff i)
        (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))) →
        G.mixedExtension.payoff i (Function.update σ i τ) ≤ G.mixedExtension.payoff i σ :=
  G.isMixedNash_iff σ

/-- With integrable unilateral payoffs, mixed Nash agrees with Nash in the integral extension. -/
example {ι : Type u} {A : ι → Type v} {V : Type w}
    [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Fintype ι] [DecidableEq ι] [LE V] (G : StrategicGame ι A V)
    (σ : StrategicGame.MixedStrategy A)
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j))))) :
    G.IsMixedNash σ ↔ G.mixedExtension.IsNash σ :=
  G.isMixedNash_iff_isNash_of_integrable σ hint

/-- Bounded measurable payoffs preserve agreement with Nash in the raw integral extension. -/
example {ι : Type u} {A : ι → Type v} [∀ i, MeasurableSpace (A i)]
    [Fintype ι] [DecidableEq ι] (G : StrategicGame ι A ℝ) [G.Measurable]
    (σ : StrategicGame.MixedStrategy A) (hbound : ∀ i, ∃ C, ∀ a, ‖G.payoff i a‖ ≤ C) :
    G.IsMixedNash σ ↔ G.mixedExtension.IsNash σ :=
  G.isMixedNash_iff_isNash_of_bdd σ hbound

/-- Strategic boundedness means each player's payoff range is bounded. -/
example {ι : Type u} {A : ι → Type v} {V : Type w} [Bornology V]
    (G : StrategicGame ι A V) [G.Bounded] (i : ι) :
    Bornology.IsBounded (Set.range (G.payoff i)) :=
  G.isBounded_payoff_range i

/-- Bounded measurable games have integrable payoffs under every independent action law. -/
example {ι : Type u} {A : ι → Type v} {V : Type w}
    [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [Fintype ι]
    (G : StrategicGame ι A V) [G.Measurable] [G.Bounded]
    (i : ι) (σ : StrategicGame.MixedStrategy A) :
    Integrable (G.payoff i) (Measure.pi (fun j ↦ (σ j : Measure (A j)))) :=
  G.integrable_payoff_of_bounded i σ

/-- Bounded measurable games identify mixed and integral-extension Nash equilibria. -/
example {ι : Type u} {A : ι → Type v} {V : Type w}
    [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [Fintype ι] [DecidableEq ι] [LE V] (G : StrategicGame ι A V) [G.Measurable] [G.Bounded]
    (σ : StrategicGame.MixedStrategy A) :
    G.IsMixedNash σ ↔ G.mixedExtension.IsNash σ :=
  G.isMixedNash_iff_isNash σ

/-- Finite games with nonempty action spaces admit mixed Nash equilibria. -/
example : ∀ {ι : Type u} {A : ι → Type v} (G : StrategicGame ι A ℝ)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)],
    ∃ σ, G.IsFiniteMixedNash σ := @StrategicGame.exists_isFiniteMixedNash

/-- Finite discrete measurable action spaces admit probability-measure mixed equilibria. -/
example : ∀ {ι : Type u} {A : ι → Type v} (G : StrategicGame ι A ℝ)
    [Fintype ι] [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, DiscreteMeasurableSpace (A i)],
    ∃ σ, G.IsMixedNash σ := @StrategicGame.exists_isMixedNash_of_finite

/-- Finite outcome games with nonempty finite action spaces admit mixed Nash equilibria. -/
example : ∀ {ι : Type u} {A : ι → Type v} {O : Type w}
    (G : OutcomeGame ι A O) (P : PayoffStructure ι O ℝ)
    [(i : ι) → MeasurableSpace (A i)] [MeasurableSpace O]
    [∀ i : ι, DiscreteMeasurableSpace (A i)] [DiscreteMeasurableSpace O]
    [G.Measurable] [Fintype ι] [DecidableEq ι] [(i : ι) → Finite (A i)]
    [∀ i : ι, Nonempty (A i)] [Finite O],
    ∃ a, (StrategicGame.ofOutcome G.mixed P.expected).IsNash a :=
  @OutcomeGame.exists_isNash_of_finite

/-- Continuous games on compact convex subsets of locally convex spaces admit pure Nash equilibria
when each payoff is quasiconcave in the player's own action. The payoff extension outside the
represented action set takes the incumbent profile's payoff. -/
example {ι : Type u} {A : ι → Type v} (G : StrategicGame ι A ℝ)
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [G.Continuous] [Finite ι] [DecidableEq ι]
    {E : ι → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
    {k : (i : ι) → Set (E i)} (e : ∀ i, A i ≃ₜ k i) (hs : ∀ i, Convex ℝ (k i))
    (h : ∀ a i, QuasiconcaveOn ℝ (k i) <| Subtype.val.extend
      ((fun s ↦ G.payoff i (Function.update a i s)) ∘ (e i).symm)
      (fun _ ↦ G.payoff i a)) :
    ∃ a, G.IsNash a := G.exists_isNash_of_quasiconcaveOn e hs h

/-- Compact convex games admit pure Nash equilibria under quasiconcavity of the zero-filled payoff
extension. -/
example {ι : Type u} {A : ι → Type v} (G : StrategicGame ι A ℝ)
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [G.Continuous] [Finite ι] [DecidableEq ι]
    {E : ι → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
    {k : (i : ι) → Set (E i)} (e : ∀ i, A i ≃ₜ k i) (hs : ∀ i, Convex ℝ (k i))
    (h : ∀ a i, QuasiconcaveOn ℝ (k i) <| Subtype.val.extend
      ((fun s ↦ G.payoff i (Function.update a i s)) ∘ (e i).symm) 0) :
    ∃ a, G.IsNash a := by
  apply G.exists_isNash_of_quasiconcaveOn e hs
  intro a i
  exact (quasiconcaveOn_subtype_val_extend_iff _ 0 (fun _ ↦ G.payoff i a)).mp (h a i)

/-- Continuous games with nonempty compact metrizable action spaces admit mixed equilibria. -/
example {ι : Type u} {A : ι → Type v} (G : StrategicGame ι A ℝ)
    [Fintype ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [G.Continuous] :
    ∃ σ, G.IsMixedNash σ := G.exists_isMixedNash_of_isCompact

/-- Simplex and outcome-distribution representations give the same mixed Nash equilibria for
arbitrary measurable outcome spaces. -/
example {ι : Type u} {A : ι → Type v} {O : Type w}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, DiscreteMeasurableSpace (A i)] [MeasurableSpace O]
    (G : OutcomeGame ι A O) (P : PayoffStructure ι O ℝ) [G.Measurable] [P.Measurable]
    (σ : StrategicGame.FiniteMixedStrategy A) :
    (StrategicGame.ofOutcome G P).IsFiniteMixedNash σ ↔
      (StrategicGame.ofOutcome G.mixed P.expected).IsNash (StrategicGame.toProbability σ) :=
  StrategicGame.isFiniteMixedNash_iff_ofOutcome_mixed_isNash G P σ

-- Pure existence preserves independent player, action, outcome, and ambient-vector universes.
universe uE uV

/-- Continuous outcome games on compact convex action sets with linearly ordered payoffs admit
pure Nash equilibria under quasiconcavity of the incumbent-payoff extension. -/
example : ∀ {ι : Type u} {A : ι → Type v} {O : Type w} {V : Type uV}
    [LinearOrder V] [TopologicalSpace V] [OrderClosedTopology V]
    (G : OutcomeGame ι A O) (P : PayoffStructure ι O V)
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    [TopologicalSpace O] [G.Continuous] [P.Continuous] [Finite ι] [DecidableEq ι]
    {E : ι → Type uE} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
    {k : (i : ι) → Set (E i)} (e : ∀ i, A i ≃ₜ k i) (_ : ∀ i, Convex ℝ (k i))
    (_ : ∀ a i, QuasiconcaveOn ℝ (k i) (Subtype.val.extend
      ((fun s ↦ P.payoff i (G.outcome (Function.update a i s))) ∘ (e i).symm)
      (fun _ ↦ P.payoff i (G.outcome a)))),
    ∃ a, (StrategicGame.ofOutcome G P).IsNash a :=
  @OutcomeGame.exists_isNash_of_quasiconcaveOn

-- Compact mixed existence retains the expected-payoff continuity hypothesis.
/-- Continuous expected payoffs and compact metrizable action spaces admit mixed Nash equilibria. -/
example : ∀ {ι : Type u} {A : ι → Type v} {O : Type w}
    (G : OutcomeGame ι A O) (P : PayoffStructure ι O ℝ)
    [Fintype ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)] [TopologicalSpace O]
    [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [MeasurableSpace O]
    [∀ i, BorelSpace (A i)] [BorelSpace O] [G.Continuous] [P.Continuous]
    [P.expected.Continuous],
    ∃ a, (StrategicGame.ofOutcome G.mixed P.expected).IsNash a :=
  @OutcomeGame.exists_isNash_of_isCompact

/-! ## Ordinal welfare -/

section OrdinalWelfare

open MathEconLib.Preferences MathEconLib.Welfare

example : ∀ {I : Type u} {X : Type v}, (I → Preference X) → Preference X :=
  @unanimousPreference

example : ∀ {I : Type u} {X : Type v}, (I → Preference X) → Set X → X → Prop :=
  @IsParetoEfficient

example : ∀ {I : Type u} {X : Type v}, (I → Preference X) → Set X → X → Prop :=
  @IsWeaklyParetoEfficient

example : ∀ {I : Type u} {X : Type v} {R : I → Preference X} {F : Set X} {x : X},
    x ∈ MathEconLib.Choice.maximizers (unanimousPreference R) F → IsParetoEfficient R F x :=
  @isParetoEfficient_of_mem_maximizers

end OrdinalWelfare

/-! ## Optimization — constrained programs (MM1, #878) -/

section Optimization

open MathEconLib.Optimization MathEconLib.Choice MathEconLib.Preferences

-- Global solutions are the shared feasible maximizers of the objective.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J),
    P.solutions = maximizers (Preference.ofUtility P.objective) P.feasible :=
  fun _ ↦ rfl

-- Feasibility is nonnegative inequality constraints and vanishing equality constraints.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J),
    P.feasible = {x | (∀ i, 0 ≤ P.ineq i x) ∧ ∀ j, P.eq j x = 0} :=
  fun _ ↦ rfl

/-- Solutions are feasible `IsMaxOn` points. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J) {x : X},
    x ∈ P.solutions ↔ x ∈ P.feasible ∧ IsMaxOn P.objective P.feasible x :=
  @ConstrainedProgram.mem_solutions_iff

-- Local solutions use the feasible-set neighbourhood filter.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [TopologicalSpace X] (x : X),
    P.IsLocalSolution x ↔ x ∈ P.feasible ∧ IsLocalMaxOn P.objective P.feasible x :=
  fun _ _ _ ↦ Iff.rfl

-- The Lagrangian adds multiplier-weighted constraint values to the objective.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] (lam : I → ℝ) (mu : J → ℝ) (x : X),
    P.lagrangian lam mu x =
      P.objective x + ∑ i, lam i * P.ineq i x + ∑ j, mu j * P.eq j x :=
  fun _ _ _ _ _ _ ↦ rfl

/-- Solutions are invariant under strictly increasing transformations of the objective. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    {φ : ℝ → ℝ}, StrictMono φ → (P.mapObjective φ).solutions = P.solutions :=
  @ConstrainedProgram.solutions_mapObjective

/-- Lagrangian sufficiency needs no differentiability or convexity. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] {lam : I → ℝ} {mu : J → ℝ} {x : X},
    x ∈ P.feasible → (∀ i, 0 ≤ lam i) → (∀ i, lam i * P.ineq i x = 0) →
      IsMaxOn (P.lagrangian lam mu) P.feasible x → x ∈ P.solutions :=
  @ConstrainedProgram.mem_solutions_of_isMaxOn_lagrangian

-- KKT points: feasibility, a stationary Lagrangian, nonnegative inequality multipliers, and
-- complementary slackness.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (lam : I → ℝ) (mu : J → ℝ) (x : X),
    P.IsKKTPoint lam mu x ↔
      x ∈ P.feasible ∧ HasFDerivAt (P.lagrangian lam mu) (0 : StrongDual ℝ X) x ∧
        (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * P.ineq i x = 0 :=
  fun _ _ _ _ _ _ _ _ ↦
    ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Minimization maximizes the negated objective over the same feasible set. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J) {x : X},
    x ∈ (P.mapObjective Neg.neg).solutions ↔
      x ∈ P.feasible ∧ IsMinOn P.objective P.feasible x :=
  @ConstrainedProgram.mem_solutions_neg_iff

/-- Local solutions are invariant under strictly increasing transformations of the objective. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [TopologicalSpace X] {φ : ℝ → ℝ}, StrictMono φ → ∀ {x : X},
    (P.mapObjective φ).IsLocalSolution x ↔ P.IsLocalSolution x :=
  @ConstrainedProgram.isLocalSolution_mapObjective_iff

/-- Multipliers scale by the slope `d > 0` of the transformation at a differentiable KKT point. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {lam : I → ℝ} {mu : J → ℝ} {x : X} {f' : StrongDual ℝ X} {φ : ℝ → ℝ} {d : ℝ},
    P.IsKKTPoint lam mu x → HasFDerivAt P.objective f' x →
      HasDerivAt φ d (P.objective x) → 0 < d →
      (P.mapObjective φ).IsKKTPoint (d • lam) (d • mu) x :=
  @ConstrainedProgram.IsKKTPoint.mapObjective

/-- The Lagrangian's derivative from the derivatives of the objective and the constraints. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f' : StrongDual ℝ X} {g' : I → StrongDual ℝ X} {h' : J → StrongDual ℝ X},
    HasFDerivAt P.objective f' x → (∀ i, HasFDerivAt (P.ineq i) (g' i) x) →
      (∀ j, HasFDerivAt (P.eq j) (h' j) x) → ∀ (lam : I → ℝ) (mu : J → ℝ),
      HasFDerivAt (P.lagrangian lam mu) (f' + ∑ i, lam i • g' i + ∑ j, mu j • h' j) x :=
  @ConstrainedProgram.hasFDerivAt_lagrangian

/-! ## Optimization — KKT with linear constraints (MM2, #892) -/

/-- Farkas' lemma for finitely many linear functionals, with equality constraints. -/
example : ∀ {V : Type u} {ι : Type v} {κ : Type w} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    (s : Finset ι) (a : ι → Module.Dual ℝ V) (e : κ → Module.Dual ℝ V) (f : Module.Dual ℝ V),
    (∀ v, (∀ i ∈ s, 0 ≤ a i v) → (∀ j, e j v = 0) → 0 ≤ f v) →
      ∃ c : ι → ℝ, ∃ d : κ → ℝ, (∀ i, 0 ≤ c i) ∧ f = ∑ i ∈ s, c i • a i + ∑ j, d j • e j :=
  @Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg

-- Affine constraints: every constraint is a continuous linear functional plus a constant.
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : ConstrainedProgram X I J),
    P.HasAffineConstraints ↔
      (∀ i, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.ineq i x = a x + b) ∧
        ∀ j, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.eq j x = a x + b :=
  fun _ ↦ Iff.rfl

/-- KKT necessity with affine constraints, at every local solution with a derivative. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [Fintype I] [Fintype J], P.HasAffineConstraints →
      ∀ {x : X}, P.IsLocalSolution x → ∀ {f' : StrongDual ℝ X}, HasFDerivAt P.objective f' x →
        ∃ lam mu, P.IsKKTPoint lam mu x :=
  @ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_affine

-- Reduced KKT conditions with nonnegativity multipliers eliminated: equivalent to full KKT for
-- `P.withNonneg`.
example : ∀ {N : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram (N → ℝ) I J)
    [Fintype N] [Fintype I] [Fintype J] [DecidableEq N] {lam : I → ℝ} {mu : J → ℝ}
    {x : N → ℝ},
    (∃ nu, P.withNonneg.IsKKTPoint (Sum.elim lam nu) mu x) ↔ P.IsKKTPointNonneg lam mu x :=
  @ConstrainedProgram.exists_isKKTPoint_withNonneg_iff

/-- KKT necessity with affine constraints and nonnegativity constraints dropped. -/
example : ∀ {N : Type u} {I : Type v} {J : Type w} [Fintype N] [Fintype I] [Fintype J]
    [DecidableEq N] {P : ConstrainedProgram (N → ℝ) I J}, P.HasAffineConstraints →
      ∀ {x : N → ℝ}, P.withNonneg.IsLocalSolution x →
        ∀ {f' : StrongDual ℝ (N → ℝ)}, HasFDerivAt P.objective f' x →
          ∃ lam mu, P.IsKKTPointNonneg lam mu x :=
  @ConstrainedProgram.IsLocalSolution.isKKTPointNonneg_of_affine

/-! ## Optimization — nonlinear KKT and constraint qualifications (MM3, #869) -/

/-- A concave function lies below its tangent along a segment. -/
example : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ} {x y : E},
    ConcaveOn ℝ s f → x ∈ s → y ∈ s →
      ∀ {m : ℝ}, HasLineDerivWithinAt ℝ f m s x (y - x) → f y - f x ≤ m :=
  @ConcaveOn.sub_le_of_hasLineDerivWithinAt

/-- KKT theorem under the Guignard constraint qualification. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [Fintype I] [Fintype J] {x : X}, P.IsLocalSolution x →
      DifferentiableAt ℝ P.objective x → (∀ i, DifferentiableAt ℝ (P.ineq i) x) →
        (∀ j, DifferentiableAt ℝ (P.eq j) x) → P.GuignardCQ x →
          ∃ lam mu, P.IsKKTPoint lam mu x :=
  @ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_guignardCQ

/-- The tangent cone lies in the linearizing cone. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} {x : X}, x ∈ P.feasible →
      (∀ i ∈ P.active x, DifferentiableAt ℝ (P.ineq i) x) →
        (∀ j, DifferentiableAt ℝ (P.eq j) x) →
          posTangentConeAt P.feasible x ⊆ P.linearizingCone x :=
  @ConstrainedProgram.posTangentConeAt_subset_linearizingCone

/-- MFCQ implies Abadie, by the implicit function theorem. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [CompleteSpace X] [Finite I] [Finite J] {x : X},
      x ∈ P.feasible → (∀ i, DifferentiableAt ℝ (P.ineq i) x) →
        (∀ j, ContDiffAt ℝ 1 (P.eq j) x) → P.MangasarianFromovitzCQ x → P.AbadieCQ x :=
  @ConstrainedProgram.abadieCQ_of_mangasarianFromovitzCQ

/-- LICQ implies MFCQ. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [Finite I] [Finite J] {x : X},
      P.LinearIndependenceCQ x → P.MangasarianFromovitzCQ x :=
  @ConstrainedProgram.mangasarianFromovitzCQ_of_linearIndependenceCQ

/-- Slater implies MFCQ. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} {x : X}, x ∈ P.feasible →
      (∀ i ∈ P.active x, DifferentiableAt ℝ (P.ineq i) x) → P.SlaterCQ →
        P.MangasarianFromovitzCQ x :=
  @ConstrainedProgram.mangasarianFromovitzCQ_of_slaterCQ

/-- Affine constraints satisfy Abadie. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [Finite I], P.HasAffineConstraints →
      ∀ {x : X}, x ∈ P.feasible → P.AbadieCQ x :=
  @ConstrainedProgram.abadieCQ_of_hasAffineConstraints

end Optimization
