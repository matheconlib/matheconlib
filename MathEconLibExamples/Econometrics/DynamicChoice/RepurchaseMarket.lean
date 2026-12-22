/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Market
public import MathEconLibExamples.Econometrics.DynamicChoice.Repurchase

/-!
# Replacement demand at posted prices

For a fixed taste type, the incumbent affects the decision to buy. Conditional
on buying, replacement shares are independent of the incumbent. Aggregating
over holdings therefore requires just one product logit per type. Retained
holdings and new purchases together form a probability distribution.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

open MathEconLib.Examples.Econometrics

namespace Repurchase

variable {S H J Price : Type*} [Fintype S] [Fintype H] [Fintype J] [Nonempty J]

variable (β : ℝ) (P : S → S → ℝ) (flow : H → ℝ) (install : S → J → H)
    (cost : S → Price → J → ℝ) (weights : S → FinDist H)

/-- The quote enters the one-time payment. We condition on one taste type.
Each weight describes a holding at the time the quote is made. -/
def posted : Demand H S Price (Option J) (FinDist (Option J)) where
  reward hi p := indices (flow hi.1) (fun j => flow (install hi.2 j) - cost hi.2 p j)
  future hi _ a v := β * RepurchaseBellman.expect P
    (fun t => v (a.elim hi.1 (install hi.2), t)) hi.2
  rule _ _ := logitRule _
  aggregate i _ law := Demand.shares (weights i) law

/-- Substituting any profile policy gives exactly the product Bellman problem. -/
theorem posted_problem (π : S → Price) :
    (posted β P flow install cost weights).problem π =
      products β P flow install (fun i => cost i (π i)) := rfl

/-- Choice scores at any quote, including a one-off deviation by a firm. -/
theorem atQuote_eq (v : H × S → ℝ) (i : S) (p : Price) (h : H) :
    (posted β P flow install cost weights).atQuote v i p h =
      logitLaw (indices (RepurchaseBellman.keep β (flow h) P (fun t => v (h, t)) i)
        (buyIndex β P flow install (fun t => cost t p) v i)) := by
  unfold Demand.atQuote
  change logitLaw _ = _
  congr 1
  funext a
  cases a <;> rfl

/-- Population at the next date, keeping the labels of the retained holdings
and of the newly purchased products distinct. Any repeated labels in the
economic state can subsequently be merged by a pushforward. -/
def nextMass (w : FinDist H) (law : H → FinDist (Option J)) : FinDist (H ⊕ J) where
  val := Sum.elim (fun h => w h * law h none) (fun j => Demand.shares w law (some j))
  property := by
    constructor
    · rintro (h | j)
      · exact mul_nonneg (w.nonneg h) ((law h).nonneg none)
      · exact (Demand.shares w law).nonneg (some j)
    · have h := (Demand.shares w law).sum_one
      rw [Fintype.sum_option] at h
      rw [Fintype.sum_sum_type]
      exact h

/-- The fraction buying with purchase log-sum x and keep score k. -/
def incidence (x k : ℝ) : ℝ := Real.exp x / (Real.exp x + Real.exp k)

/-- For a fixed type the product logit is computed once, even with many
incumbent holdings. The weighted sum over holdings is scalar. -/
theorem sales (w : FinDist H) (law : H → FinDist (Option J))
    (k : H → ℝ) (b : J → ℝ) (hl : ∀ h, law h = logitLaw (indices (k h) b)) (j : J) :
    Demand.shares w law (some j) =
      (∑ h, w h * incidence (logSum b) (k h)) * logitLaw b j := by
  change (∑ h, w h * law h (some j)) = _
  simp only [hl, buy_probability, incidence, Finset.sum_mul, mul_assoc]

/-- The original mass times the probability of keeping that holding. -/
theorem retained (w : FinDist H) (law : H → FinDist (Option J))
    (k : H → ℝ) (b : J → ℝ) (hl : ∀ h, law h = logitLaw (indices (k h) b)) (h : H) :
    nextMass w law (.inl h) = w h * (1 - incidence (logSum b) (k h)) := by
  change w h * law h none = _
  rw [hl]
  congr 1
  change Real.exp (k h) / (∑ a, Real.exp (indices (k h) b a)) = _
  rw [denominator, incidence, logSum, Real.exp_log (den_pos b), add_comm (Real.exp (k h))]
  exact (eq_sub_iff_add_eq.mpr (by
    rw [← add_div, add_comm, div_self (add_pos (den_pos b) (Real.exp_pos _)).ne']))

/-- The full update for new products at any proposed profile. -/
theorem posted_sales (v : H × S → ℝ) (i : S) (p : Price) (j : J) :
    let b := buyIndex β P flow install (fun t => cost t p) v i
    let k := fun h => RepurchaseBellman.keep β (flow h) P (fun t => v (h, t)) i
    let D := posted β P flow install cost weights
    nextMass (weights i) (D.atQuote v i p) (.inr j) =
      (∑ h, weights i h * incidence (logSum b) (k h)) * logitLaw b j :=
  sales (weights i) _ _ _ (atQuote_eq β P flow install cost weights v i p) j

end Repurchase

end MathEconLib.Examples.Econometrics.DynamicChoice
