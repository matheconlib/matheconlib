/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Bellman
public import MathEconLibExamples.Econometrics.AR1Repurchase
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From a dynamic choice problem to durable replacement

[Mustafa's example](https://github.com/matheconlib/matheconlib/pull/957)
uses a purchase inclusive value on the grid. At an observation the index is
computed from products. The two reductions below keep these operations distinct.
The consumer pays once and has no resale proceeds. A new product's payoff and
continuation are independent of the previous holding, conditional on type.

Gowrisankaran and Rysman (2012), *Dynamics of Consumer Demand for New Durable
Goods*, [JPE](https://doi.org/10.1086/669540). This module covers the Bellman
and probability identities, leaving estimation and stationarity of the fitted
aggregate process separate.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

open MathEconLib.Examples.Econometrics

namespace Repurchase

variable {S H J : Type*} [Fintype S]

/-- One holding on the interpolation grid. True means keep, false means take
the inclusive purchase option, whose continuation is already in the index. -/
def conditional (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) : Problem S Bool where
  reward i a := if a then f else x i
  future i a v := if a then β * RepurchaseBellman.expect P v i else 0
  surplus _ := logit Bool

/-- Every update, including signed extrapolation, agrees with the original block. -/
theorem conditional_step (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ) :
    (conditional β f x P).step v = RepurchaseBellman.step β f x P v := by
  funext i
  simp [conditional, Problem.step, Problem.score, logit, logSum,
    RepurchaseBellman.step, RepurchaseBellman.keep, add_comm]

/-- Instantiate the old fitted transition. Both formulations have the same
fixed points for every specified grid, including strictly clipped slopes. -/
theorem fitted_fixed_iff [DecidableEq S] {Q O : Type*} [Fintype Q] [Fintype O]
    (lo hi : S → Q → S) (w z : Q → ℝ) (c : ℝ) (lag lead : O → ℝ)
    (β f : ℝ) (x v : S → ℝ) :
    let P := AR1Repurchase.kernel lo hi w z c lag lead x
    (conditional β f x P).step v = v ↔ v = RepurchaseBellman.step β f x P v := by
  dsimp only
  rw [conditional_step, eq_comm]

/-- A signed row evaluated at any mapping into a larger state space. -/
theorem row_bound {X : Type*} [Fintype X] {β : ℝ} {P : S → S → ℝ} {q : ℝ≥0}
    (hb : ∀ i, ∑ j, |β * P i j| ≤ q) (i : S) (next : S → X) (v w : X → ℝ) :
    |β * RepurchaseBellman.expect P (fun j => v (next j)) i -
      β * RepurchaseBellman.expect P (fun j => w (next j)) i| ≤ q * ‖v - w‖ := by
  have he : β * RepurchaseBellman.expect P (fun j => v (next j)) i -
      β * RepurchaseBellman.expect P (fun j => w (next j)) i =
      ∑ j, β * P i j * (v (next j) - w (next j)) := by
    simp only [RepurchaseBellman.expect, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
      mul_assoc]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, |β * P i j| * ‖v - w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) (next j)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)

/-- A row may be signed. The discount is counted exactly once. -/
theorem conditional_bound {β : ℝ} {P : S → S → ℝ} {q : ℝ≥0}
    (hb : ∀ i, ∑ j, |β * P i j| ≤ q) (f : ℝ) (x : S → ℝ) :
    (conditional β f x P).Bound q := by
  intro i a v w
  cases a
  · simpa [conditional] using mul_nonneg q.coe_nonneg (norm_nonneg (v - w))
  · exact row_bound hb i id v w

section Products

variable [Fintype J] [Nonempty J]

/-- Keep is indexed by none. Each purchase is indexed by its product. -/
def indices (k : ℝ) (b : J → ℝ) : Option J → ℝ
  | none => k
  | some j => b j

omit [Nonempty J] in
theorem denominator (k : ℝ) (b : J → ℝ) :
    ∑ a, Real.exp (indices k b a) = Real.exp k + ∑ j, Real.exp (b j) := by
  rw [Fintype.sum_option]
  rfl

/-- First choose whether to buy, then choose among products. -/
theorem buy_probability (k : ℝ) (b : J → ℝ) (j : J) :
    logitLaw (indices k b) (some j) =
      (Real.exp (logSum b) / (Real.exp (logSum b) + Real.exp k)) * logitLaw b j := by
  change Real.exp (b j) / (∑ a, Real.exp (indices k b a)) =
    _ * (Real.exp (b j) / (∑ i, Real.exp (b i)))
  rw [denominator, logSum, Real.exp_log (den_pos b), add_comm (Real.exp k)]
  have hp := den_pos b
  have h := add_pos hp (Real.exp_pos k)
  field_simp

/-- An incumbent can change purchase incidence. The relative odds of two
replacements are invariant at a fixed type and fixed purchase indices. -/
theorem odds_invariant (k k' : ℝ) (b : J → ℝ) (j l : J) :
    logitLaw (indices k b) (some j) * logitLaw (indices k' b) (some l) =
    logitLaw (indices k b) (some l) * logitLaw (indices k' b) (some j) := by
  simp only [buy_probability]
  ring

/-- A product installs a new holding. Its charge is paid on the purchase date only. -/
def products (β : ℝ) (P : S → S → ℝ) (flow : H → ℝ)
    (install : S → J → H) (cost : S → J → ℝ) : Problem (H × S) (Option J) where
  reward hi := indices (flow hi.1) (fun j => flow (install hi.2 j) - cost hi.2 j)
  future hi a v :=
    β * RepurchaseBellman.expect P
      (fun t => v (a.elim hi.1 (install hi.2), t)) hi.2
  surplus _ := logit (Option J)

/-- The same row condition handles the entire holding-by-market problem,
including switching to a new durable. -/
theorem products_bound [Fintype H] {β : ℝ} {P : S → S → ℝ} {q : ℝ≥0}
    (hb : ∀ i, ∑ j, |β * P i j| ≤ q) (flow : H → ℝ)
    (install : S → J → H) (cost : S → J → ℝ) :
    (products β P flow install cost).Bound q := by
  intro hi a v w
  exact row_bound hb hi.2 (fun t => (a.elim hi.1 (install hi.2), t)) v w

/-- Purchase indices depend on the new holding and its future, with the same
market transition for both actions. -/
def buyIndex (β : ℝ) (P : S → S → ℝ) (flow : H → ℝ)
    (install : S → J → H) (cost : S → J → ℝ) (v : H × S → ℝ) (i : S) (j : J) : ℝ :=
  flow (install i j) - cost i j +
    β * RepurchaseBellman.expect P (fun t => v (install i j, t)) i

/-- At observed menus the full product update factors through the *endogenous*
inclusive value of purchasing. No assumption on its time series is used. -/
theorem products_step (β : ℝ) (P : S → S → ℝ) (flow : H → ℝ)
    (install : S → J → H) (cost : S → J → ℝ) (v : H × S → ℝ) (h : H) (i : S) :
    (products β P flow install cost).step v (h, i) =
      RepurchaseBellman.step β (flow h)
        (fun t => logSum (buyIndex β P flow install cost v t)) P (fun t => v (h, t)) i := by
  let b := buyIndex β P flow install cost v i
  let k := RepurchaseBellman.keep β (flow h) P (fun t => v (h, t)) i
  have he : (products β P flow install cost).score v (h, i) = indices k b := by
    funext a
    cases a <;> rfl
  unfold Problem.step
  rw [he]
  change Real.log (∑ a, Real.exp (indices k b a)) =
    Real.log (Real.exp (logSum b) + Real.exp k)
  rw [denominator, logSum, Real.exp_log (den_pos b), add_comm]

end Products

end Repurchase

end MathEconLib.Examples.Econometrics.DynamicChoice
