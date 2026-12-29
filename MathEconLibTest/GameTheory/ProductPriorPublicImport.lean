/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Auction.Basic

/-!
# Product-prior independence through the leaf public import

Compile-time pins for the opponent-independence lemmas, reached only through the public import of
`MathEconLib.Auction.Basic`. The two `BayesianPrior` pins state their lemmas for a dependent
family of coordinate types whose universe is independent of the index universe. The `iIndepFun`
pin also leaves the index type arbitrary, without `Fintype` or `Countable`. Narrowing either
signature, or dropping a lemma from the public export, fails the build. The auction pin fixes the
signature of `Auction.independentOfOpponents`, which is proved through the product-prior lemma.
-/

open MeasureTheory ProbabilityTheory
open MathEconLib MathEconLib.GameTheory.BayesianPrior

universe u v

/-! ### Opponent independence for priors over a dependent type family -/

example {I : Type u} {Θ : I → Type v} [∀ i, MeasurableSpace (Θ i)] {μ : Measure (∀ i, Θ i)}
    (h : iIndepFun (fun i (θ : ∀ j, Θ j) ↦ θ i) μ) : IsIndependentOfOpponents μ :=
  isIndependentOfOpponents_of_iIndepFun h

example {I : Type u} {Θ : I → Type v} [∀ i, MeasurableSpace (Θ i)] [Fintype I]
    (ν : ∀ i, Measure (Θ i)) [∀ i, IsProbabilityMeasure (ν i)] :
    IsIndependentOfOpponents (Measure.pi ν) :=
  isIndependentOfOpponents_pi ν

/-! ### Independent private values -/

example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {n : ℕ}
    (A : Auction Ω n) [A.IsIPV] : IsIndependentOfOpponents A.typeLaw :=
  A.independentOfOpponents
