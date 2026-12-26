/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitAutomobile
public import MathEconLibExamples.Econometrics.QuantalPricing.Entropy
public import MathEconLibExamples.Econometrics.QuantalPricing.Existence
public import MathEconLibExamples.Econometrics.QuantalPricing.Supply
import Mathlib.Tactic.Ring

/-!
# One mixed-logit demand table, several pricing rules

Firm i owns products (i,j) and chooses a portfolio of prices from its finite menu.
Demand includes an outside good and a finite distribution of price sensitivities.
At every price profile, the factorized evaluator from the automobile example gives
the payoff table used by all solution concepts. The distribution over consumers
is separate from the firms' distributions over prices.

This is a finite price-grid extension of Steven Berry, James Levinsohn and Ariel Pakes
(1995), *Automobile Prices in Market Equilibrium*, Econometrica 63(4), 841–890,
[DOI](https://doi.org/10.2307/2171802). The alternative pricing rules impose different
restrictions on supply. Demand and the available menus enter as known inputs.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing

open MathEconLib.Examples.Econometrics.MixedLogitAutomobile

/-- Inputs to one market. T indexes consumer draws, I firms, J products within
a firm and A i the feasible price vectors of firm i. -/
structure Market (I J T : Type*) (A : I → Type*) [Fintype T] where
  /-- Prices for every portfolio in the menu. -/
  price : ∀ i, A i → J → ℝ
  /-- Nonprice mean utility, including the market-specific demand shock. -/
  base : I × J → ℝ
  /-- Draw-specific nonprice utility. -/
  taste : T → I × J → ℝ
  /-- Price disutility per monetary unit. -/
  alpha : T → ℝ
  /-- Probabilities of consumer types. -/
  weight : T → ℝ
  /-- Number or mass of consumers in the market. -/
  size : ℝ
  /-- Each consumer dislikes a higher price. -/
  alpha_pos : ∀ t, 0 < alpha t
  /-- Zero mass types are permitted. -/
  weight_nonneg : ∀ t, 0 ≤ weight t
  /-- Consumer mass is normalized separately from market size. -/
  weight_sum : ∑ t, weight t = 1
  /-- Market size is positive. -/
  size_pos : 0 < size

namespace Market

variable {I J T : Type*} {A : I → Type*} [Fintype T] (D : Market I J T A)

/-- A draw's utility adjustment at a profile of price vectors. -/
def adjustment (x : ∀ i, A i) (t : T) (k : I × J) : ℝ :=
  D.taste t k - D.alpha t * D.price k.1 (x k.1) k.2

variable [Fintype I] [Fintype J]

/-- Predicted sales from the factorized mixed-logit evaluator. -/
def quantity (i : I) (x : ∀ i, A i) (j : J) : ℝ :=
  D.size * share D.base D.base (D.adjustment x) 0 D.weight (i, j)

/-- The computational choice of reference utilities and row shifts leaves quantities unchanged. -/
theorem quantity_recenter (c : I × J → ℝ) (b : T → ℝ) (i : I) (x : ∀ i, A i) (j : J) :
    D.quantity i x j = D.size * share D.base c (D.adjustment x) b D.weight (i, j) := by
  simp only [quantity, share_eq_mixedLogit]

/-- Household choice probabilities aggregate before the firm takes expectations over rivals. -/
theorem quantity_eq (i : I) (x : ∀ i, A i) (j : J) :
    D.quantity i x j = D.size * ∑ t, D.weight t *
      Real.exp (D.base (i, j) + D.adjustment x t (i, j)) /
        (1 + ∑ k, Real.exp (D.base k + D.adjustment x t k)) := by
  rw [quantity, share_eq_mixedLogit]

/-- Portfolio revenue, before subtracting production costs. -/
def revenue (i : I) (x : ∀ i, A i) : ℝ :=
  ∑ j, D.price i (x i) j * D.quantity i x j

/-- The same operating profits feed every pricing game. -/
def earnings (c : I → J → ℝ) (i : I) (x : ∀ i, A i) : ℝ :=
  D.revenue i x - ∑ j, D.quantity i x j * c i j

theorem earnings_eq (c : I → J → ℝ) (i : I) (x : ∀ i, A i) :
    D.earnings c i x = ∑ j, (D.price i (x i) j - c i j) * D.quantity i x j := by
  rw [earnings, revenue, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A single decision maker chooses all prices, retaining each product's cost. -/
def joint (c : I → J → ℝ) :
    Strategic.Game Unit (∀ i, A i) (fun _ ↦ ∀ i, A i) where
  current x _ := x
  feasible _ _ _ := True
  value _ _ y := ∑ i, D.earnings c i y

/-- A change in control replaces unilateral deviations by joint repricing. -/
theorem joint_iff (c : I → J → ℝ) (x : ∀ i, A i) :
    (D.joint c).Equilibrium x ↔
      ∀ y, ∑ i, D.earnings c i y ≤ ∑ i, D.earnings c i x := by
  simp [Strategic.Game.Equilibrium, joint]

variable [DecidableEq I]

/-- A firm may replace its entire price vector. -/
def bertrand (c : I → J → ℝ) : Strategic.Game I (∀ i, A i) A where
  current x := x
  feasible _ _ _ := True
  value x i a := D.earnings c i (Function.update x i a)

theorem bertrand_iff (c : I → J → ℝ) (x : ∀ i, A i) :
    (D.bertrand c).Equilibrium x ↔
      ∀ i a, D.earnings c i (Function.update x i a) ≤ D.earnings c i x := by
  simp [Strategic.Game.Equilibrium, bertrand]

variable [∀ i, Fintype (A i)]

/-- A distribution over feasible price vectors. Zero regularization gives mixed Nash. -/
def pricing (c : I → J → ℝ) (τ : I → ℝ) :=
  Strategic.quantal (D.earnings c) τ

theorem mixed_nash_iff (c : I → J → ℝ) (p : Profile A) :
    (D.pricing c 0).Equilibrium p ↔ (∀ i, Simplex (p i)) ∧
      ∀ i a, mean p (deviations (D.earnings c) i a) ≤
        ∑ b, p i b * mean p (deviations (D.earnings c) i b) :=
  Strategic.quantal_zero_iff _ _

variable [∀ i, Nonempty (A i)]

theorem qre_iff (c : I → J → ℝ) {τ : I → ℝ} (ht : ∀ i, 0 < τ i) (p : Profile A) :
    (D.pricing c τ).Equilibrium p ↔ reply (deviations (D.earnings c)) τ p = p :=
  Strategic.quantal_iff _ ht p

theorem exists_qre (c : I → J → ℝ) {τ : I → ℝ} (ht : ∀ i, 0 < τ i) :
    ∃ p, (D.pricing c τ).Equilibrium p := by
  obtain ⟨p, hp⟩ := exists_reply (deviations (D.earnings c)) τ
  exact ⟨p, (D.qre_iff c ht p).mpr hp⟩

variable {M : Type*} (data : M → Market I J T A) (p : M → Profile A)

/-- A simultaneous fit has the same costs and noise across all markets. -/
theorem fit_iff (c : I → J → ℝ) {τ : I → ℝ} (ht : ∀ i, 0 < τ i) :
    (∀ m, ((data m).pricing c τ).Equilibrium (p m)) ↔
      SupplyQREFit (fun m ↦ (data m).quantity) (fun m ↦ (data m).revenue) p c τ :=
  forall_congr' fun m ↦ (data m).qre_iff c ht (p m)

/-- Conditional on a fit of the given demand system, identification of costs and
noise is exactly a rank condition for each firm. Prices alone do not supply the
action probabilities used here. Multiple equilibria in a market are allowed. -/
theorem identified_iff (r : ∀ i, M → A i) {c : I → J → ℝ} {τ : I → ℝ}
    (ht : ∀ i, 0 < τ i) (hf : ∀ m, ((data m).pricing c τ).Equilibrium (p m)) :
    (∀ d σ, (∀ i, 0 < σ i) → (∀ m, ((data m).pricing d σ).Equilibrium (p m)) →
      d = c ∧ σ = τ) ↔
      ∀ i, Function.Injective (jointMap
        (conditionalQuantity (fun m ↦ (data m).quantity) p i) (fun m ↦ p m i) (r i)) := by
  rw [← supplyQRE_unique_iff_firm_rank _ _ p r ht ((fit_iff data p c ht).mp hf)]
  exact forall_congr' fun d ↦ forall_congr' fun σ ↦ forall_congr' fun hσ ↦
    imp_congr (fit_iff data p d hσ) Iff.rfl

end Market
end MathEconLib.Examples.Econometrics.QuantalPricing
