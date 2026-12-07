/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Product-prior independence through the umbrella import

Compile-time pins for the opponent-independence lemmas, reached only through the public umbrella
`MathEconLib`. The two `BayesianPrior` pins state their lemmas for a dependent family of coordinate
types whose universe is independent of the index universe. The `iIndepFun` pin also leaves the
index type arbitrary, without `Fintype` or `Countable`. Narrowing either signature, making a lemma
private, or dropping it from the umbrella's public re-exports fails the build. The auction pin
fixes the signature of `Auction.independentOfOpponents`. Names are fully qualified so that no other
namespace exported by the umbrella can make a pin ambiguous.
-/

open MeasureTheory ProbabilityTheory

universe u v

/-! ### Opponent independence for priors over a dependent type family -/

example {I : Type u} {Θ : I → Type v} [∀ i, MeasurableSpace (Θ i)] {μ : Measure (∀ i, Θ i)}
    (h : iIndepFun (fun i (θ : ∀ j, Θ j) ↦ θ i) μ) :
    MathEconLib.GameTheory.BayesianPrior.IsIndependentOfOpponents μ :=
  MathEconLib.GameTheory.BayesianPrior.isIndependentOfOpponents_of_iIndepFun h

example {I : Type u} {Θ : I → Type v} [∀ i, MeasurableSpace (Θ i)] [Fintype I]
    (ν : ∀ i, Measure (Θ i)) [∀ i, IsProbabilityMeasure (ν i)] :
    MathEconLib.GameTheory.BayesianPrior.IsIndependentOfOpponents (Measure.pi ν) :=
  MathEconLib.GameTheory.BayesianPrior.isIndependentOfOpponents_pi ν

/-! ### Independent private values -/

example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {n : ℕ}
    (A : MathEconLib.Auction Ω n) [A.IsIPV] :
    MathEconLib.GameTheory.BayesianPrior.IsIndependentOfOpponents A.typeLaw :=
  MathEconLib.Auction.independentOfOpponents A
