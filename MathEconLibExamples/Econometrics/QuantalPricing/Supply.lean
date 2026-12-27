/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Rank
public import MathEconLibExamples.Econometrics.QuantalPricing.Game
import Mathlib.Tactic.Ring

/-!
# Supply identification in simultaneous independent logit games

Pure-profile quantities and revenues are integrated against the observed
independent action distributions after replacing the firm's own action.
Parameters are firm-specific and common across markets. Rank determines their
uniqueness conditional on an existing simultaneous QRE fit; it does not assert
that the data admit a fit.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing
open scoped BigOperators
variable {M I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Pure-profile profits with unrestricted, constant marginal costs. -/
def supplyProfit (Q : M → I → (∀ i, A i) → J → ℝ)
    (R : M → I → (∀ i, A i) → ℝ) (c : I → J → ℝ) (m : M) :
    I → (∀ i, A i) → ℝ :=
  fun i x ↦ R m i x - ∑ j, Q m i x j * c i j

/-- Quantity conditional on the firm's own action, integrating independent
opponents. Replacing its draw removes its own random action from the payoff. -/
def conditionalQuantity (Q : M → I → (∀ i, A i) → J → ℝ)
    (p : M → Profile A) (i : I) (m : M) (a : A i) (j : J) : ℝ :=
  mean (p m) (fun x ↦ Q m i (Function.update x i a) j)

/-- Conditional revenue under the same independent opponents. -/
def conditionalRevenue (R : M → I → (∀ i, A i) → ℝ)
    (p : M → Profile A) (i : I) (m : M) (a : A i) : ℝ :=
  mean (p m) (fun x ↦ R m i (Function.update x i a))

omit [∀ i, Nonempty (A i)] in
/-- Expected pure-profile profit equals revenue less cost times expected
quantities; the conditional means are computed from the game's primitives. -/
theorem mean_supplyProfit (Q : M → I → (∀ i, A i) → J → ℝ)
    (R : M → I → (∀ i, A i) → ℝ) (p : M → Profile A)
    (c : I → J → ℝ) (m : M) (i : I) (a : A i) :
    mean (p m) (deviations (supplyProfit Q R c m) i a) =
      profit (conditionalQuantity Q p i m) (conditionalRevenue R p i m) (c i) a := by
  simp only [deviations, supplyProfit, profit, conditionalQuantity, conditionalRevenue,
    mean, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The observed distributions are simultaneous logit responses to each other
in every market, using the pure-profile supply profits. -/
def SupplyQREFit (Q : M → I → (∀ i, A i) → J → ℝ)
    (R : M → I → (∀ i, A i) → ℝ) (p : M → Profile A)
    (c : I → J → ℝ) (τ : I → ℝ) : Prop :=
  ∀ m, reply (deviations (supplyProfit Q R c m)) τ (p m) = p m

omit [∀ i, Nonempty (A i)] in
/-- A simultaneous QRE fit is precisely the collection of firm conditional
logit fits against the observed independent opponents. -/
theorem supplyQREFit_iff_firm_fit
    (Q : M → I → (∀ i, A i) → J → ℝ) (R : M → I → (∀ i, A i) → ℝ)
    (p : M → Profile A) (c : I → J → ℝ) (τ : I → ℝ) :
    SupplyQREFit Q R p c τ ↔ ∀ i m, p m i = response (τ i)
      (profit (conditionalQuantity Q p i m) (conditionalRevenue R p i m) (c i)) := by
  have he (m : M) (i : I) : reply (deviations (supplyProfit Q R c m)) τ (p m) i =
      response (τ i)
        (profit (conditionalQuantity Q p i m) (conditionalRevenue R p i m) (c i)) := by
    unfold reply
    congr 1
    funext a
    exact mean_supplyProfit Q R p c m i a
  constructor
  · intro h i m
    exact (congrFun (h m) i).symm.trans (he m i)
  · intro h m
    funext i
    exact (he m i).trans (h i m).symm

/-- Exact simultaneous-game specification equations for positive normalized
observed profiles and positive firm noise. -/
theorem supplyQREFit_iff_logOdds
    (Q : M → I → (∀ i, A i) → J → ℝ) (R : M → I → (∀ i, A i) → ℝ)
    (p : M → Profile A) (r : ∀ i, M → A i) (c : I → J → ℝ) (τ : I → ℝ)
    (hp : ∀ m i a, 0 < p m i a) (hp₁ : ∀ m i, ∑ a, p m i a = 1)
    (hτ : ∀ i, 0 < τ i) :
    SupplyQREFit Q R p c τ ↔ ∀ i m a,
      (∑ j, (conditionalQuantity Q p i m a j -
        conditionalQuantity Q p i m (r i m) j) * c i j) +
        τ i * logOdds (p m i) (r i m) a =
        conditionalRevenue R p i m a - conditionalRevenue R p i m (r i m) := by
  rw [supplyQREFit_iff_firm_fit]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro m
  exact response_profit_iff (hτ i) _ _ _ _ _ (hp m i) (hp₁ m i)

/-- At an existing simultaneous QRE fit, all common firm cost and noise
parameters are unique exactly when every firm's stacked augmented design has
full column rank. Costs are unrestricted real vectors, and noise is positive. -/
theorem supplyQRE_unique_iff_firm_rank
    (Q : M → I → (∀ i, A i) → J → ℝ) (R : M → I → (∀ i, A i) → ℝ)
    (p : M → Profile A) (r : ∀ i, M → A i)
    {c : I → J → ℝ} {τ : I → ℝ} (hτ : ∀ i, 0 < τ i)
    (hc : SupplyQREFit Q R p c τ) :
    (∀ d σ, (∀ i, 0 < σ i) → SupplyQREFit Q R p d σ → d = c ∧ σ = τ) ↔
      ∀ i, Function.Injective
        (jointMap (conditionalQuantity Q p i) (fun m ↦ p m i) (r i)) := by
  have hf := (supplyQREFit_iff_firm_fit Q R p c τ).mp hc
  constructor
  · intro hu i
    apply (joint_unique_iff_rank (conditionalQuantity Q p i) (conditionalRevenue R p i)
      (fun m ↦ p m i) (r i) (hτ i) (hf i)).mp
    intro d σ hσ hd
    have ht : ∀ k, 0 < Function.update τ i σ k := by
      intro k
      by_cases h : k = i
      · subst k
        simpa using hσ
      · simpa [Function.update_of_ne h] using hτ k
    have hfit : SupplyQREFit Q R p (Function.update c i d) (Function.update τ i σ) := by
      apply (supplyQREFit_iff_firm_fit Q R p _ _).mpr
      intro k m
      by_cases h : k = i
      · subst k
        simpa using hd m
      · simpa [Function.update_of_ne h] using hf k m
    obtain ⟨hc', ht'⟩ := hu _ _ ht hfit
    exact ⟨by simpa using congrFun hc' i, by simpa using congrFun ht' i⟩
  · intro hrank d σ hσ hd
    have hg := (supplyQREFit_iff_firm_fit Q R p d σ).mp hd
    have he (i : I) : d i = c i ∧ σ i = τ i :=
      (joint_unique_iff_rank (conditionalQuantity Q p i) (conditionalRevenue R p i)
        (fun m ↦ p m i) (r i) (hτ i) (hf i)).mpr (hrank i) (d i) (σ i) (hσ i) (hg i)
    exact ⟨funext fun i ↦ (he i).1, funext fun i ↦ (he i).2⟩

end MathEconLib.Examples.Econometrics.QuantalPricing
