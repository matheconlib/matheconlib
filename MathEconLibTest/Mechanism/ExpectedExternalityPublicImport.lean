/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib.Mechanism

/-!
# Public expected-externality (AGV) interface

The mechanism umbrella exposes expected Groves and AGV mechanisms, equal-share redistribution,
their budget-balance and Bayesian incentive theorems, and the one-agent case.
-/

open MeasureTheory MathEconLib MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.GameTheory.BayesianPrior

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
variable (g : (i : I) → T i → ℝ)

example (i : I) (r : Profile T) :
    balancedTransfer g i r =
      g i (r i) - (1 / ((Fintype.card I : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, g j (r j) := rfl

example (hI : Fintype.card I ≠ 1) (r : Profile T) : ∑ i, balancedTransfer g i r = 0 :=
  sum_balancedTransfer g hI r

example (f : Profile T → O) (hI : Fintype.card I ≠ 1) :
    Mechanism.IsBudgetBalanced (⟨f, balancedTransfer g⟩ : DirectMechanism I T O) :=
  isBudgetBalanced_balancedTransfer f g hI

variable [∀ i, MeasurableSpace (T i)]
variable (E : QuasilinearEnvironment I T O) (μ : Measure (Profile T)) (f : Profile T → O)
variable (h : (i : I) → OpponentProfile T i → ℝ) (F : Set O)

example (i : I) (r : T i) :
    expectedExternality E μ f i r =
      ∫ θo, E.welfareExcl i (insert i r θo) (f (insert i r θo)) ∂(μ.map (drop i)) := rfl

example (i : I) (r : Profile T) :
    (expectedGroves E μ f h).transfer i r = expectedExternality E μ f i (r i) - h i (drop i r) :=
  rfl

example : (agv E μ f).transfer = balancedTransfer (expectedExternality E μ f) := rfl

example : agv E μ f = expectedGroves E μ f (agvRebate E μ f) := agv_eq_expectedGroves E μ f

example : Mechanism.IsBudgetBalanced (agv E μ f) := isBudgetBalanced_agv E μ f

example (hI : Fintype.card I = 1) (i : I) (r : Profile T) : (agv E μ f).transfer i r = 0 :=
  transfer_agv_eq_zero_of_card_eq_one E μ f hI i r

section Finite

variable [∀ i, Finite (T i)] [∀ i, MeasurableSingletonClass (T i)] [IsProbabilityMeasure μ]

example (hind : IsIndependentOfOpponents μ) (hpriv : E.IsPrivateValues) (i : I) (s r : T i) :
    interimUtility E (expectedGroves E μ f h) μ (independentBeliefs hind) i s r =
      (∫ θo, E.totalValue (insert i s θo) (f (insert i r θo)) ∂(μ.map (drop i))) -
        ∫ θo, h i θo ∂(μ.map (drop i)) :=
  interimUtility_expectedGroves E μ f hind hpriv h i s r

example (hind : IsIndependentOfOpponents μ) (hpriv : E.IsPrivateValues)
    (hmax : DirectMechanism.IsTotalValueMaximizingOn E (expectedGroves E μ f h) F) :
    IsBIC E (expectedGroves E μ f h) μ (independentBeliefs hind) :=
  isBIC_expectedGroves E μ f hind hpriv h F hmax

example (hind : IsIndependentOfOpponents μ) (hpriv : E.IsPrivateValues)
    (hmax : DirectMechanism.IsTotalValueMaximizingOn E (agv E μ f) F) :
    IsBIC E (agv E μ f) μ (independentBeliefs hind) :=
  isBIC_agv E μ f hind hpriv F hmax

example (hind : IsIndependentOfOpponents μ) (hpriv : E.IsPrivateValues)
    (hmax : DirectMechanism.IsTotalValueMaximizingOn E (agv E μ f) F) :
    DirectMechanism.IsTotalValueMaximizingOn E (agv E μ f) F ∧
      IsBIC E (agv E μ f) μ (independentBeliefs hind) ∧
      Mechanism.IsBudgetBalanced (agv E μ f) :=
  agv_theorem E μ f hind hpriv F hmax

end Finite

example {ν : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)] :
    IsIndependentOfOpponents (Measure.pi ν) :=
  isIndependentOfOpponents_pi ν
