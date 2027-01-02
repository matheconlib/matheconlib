/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Bellman
public import Mathlib.Data.Fintype.Prod

/-!
# Expected maxima and transitory private information

A finite shock law averages the best utility in a nonempty feasible menu.
Expanding the menu weakly increases this flexibility value. Conditional
independence of next period's shock, given next period's public state, reduces
an arbitrary joint transition expectation to an expected next-period maximum.
The next-period score is arbitrary, so the reduction also applies to dated
finite-horizon recursions; stationarity is not required.

Tomasz Strzalecki (2025), *Stochastic Choice Theory*,
[chapter 8](https://doi.org/10.1017/9781009512749.012) and
[chapter 12](https://doi.org/10.1017/9781009512749.017).
These are finite-state, finite-shock counterparts; conditional independence
is an explicit premise, not a conclusion about observed data.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.DynamicChoice

variable {S A E : Type*} [Fintype E]

/-- Ex ante utility when the agent observes the shock before choosing from the menu. -/
def expectedMax (m : Finset A) (hm : m.Nonempty) (p : FinDist E)
    (shock : E → A → ℝ) : Surplus A where
  eval u := p.expect (fun e => (menuMax m hm).eval (fun a => u a + shock e a))
  compare u v c h := by
    have he := p.expect_mono
      (fun e => (menuMax m hm).eval (fun a => u a + shock e a))
      (fun e => c + (menuMax m hm).eval (fun a => v a + shock e a))
      (fun e => by
        rw [add_comm c]
        apply (menuMax m hm).compare
        intro a
        calc
          u a + shock e a ≤ (v a + c) + shock e a := add_le_add (h a) le_rfl
          _ = (v a + shock e a) + c := by ac_rfl)
    rw [p.expect_const_add, add_comm c] at he
    exact he

/-- More feasible options weakly increase the value of choosing after information arrives. -/
theorem expectedMax_mono_menu {m n : Finset A} (hm : m.Nonempty) (hn : n.Nonempty)
    (hmn : m ⊆ n) (p : FinDist E) (shock : E → A → ℝ) (u : A → ℝ) :
    (expectedMax m hm p shock).eval u ≤ (expectedMax n hn p shock).eval u := by
  apply p.expect_mono
  intro e
  simp only [menuMax]
  exact Finset.sup'_le hm _ (fun a ha => Finset.le_sup' (fun b => u b + shock e b) (hmn ha))

/-- With zero shocks, averaging recovers the deterministic maximum. -/
theorem expectedMax_zero (m : Finset A) (hm : m.Nonempty) (p : FinDist E) (u : A → ℝ) :
    (expectedMax m hm p (fun _ _ => 0)).eval u = (menuMax m hm).eval u := by
  simp only [expectedMax, add_zero, FinDist.expect_const]

/-- Finite one-step Bellman utility of current consumption and a continuation
menu (equation (8.1)); the law may be selected conditional on current information. -/
def menuValue (flow β : ℝ) (m : Finset A) (hm : m.Nonempty)
    (p : FinDist E) (next : E → A → ℝ) : ℝ :=
  flow + β * p.expect (fun e => (menuMax m hm).eval (next e))

/-- Preference for flexibility with the current flow and conditional law held fixed. -/
theorem menuValue_mono {m n : Finset A} (hm : m.Nonempty) (hn : n.Nonempty)
    (hmn : m ⊆ n) (flow β : ℝ) (hβ : 0 ≤ β) (p : FinDist E) (next : E → A → ℝ) :
    menuValue flow β m hm p next ≤ menuValue flow β n hn p next := by
  unfold menuValue
  simp only [menuMax]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hβ
  exact p.expect_mono _ _ (fun e =>
    Finset.sup'_le hm _ (fun a ha => Finset.le_sup' _ (hmn ha)))

variable [Fintype S]

/-- The next private shock depends only on the next public state. In particular,
the public transition law does not depend on the current private shock. -/
def ConditionalIndependence (joint : S → E → A → FinDist (S × E))
    (row : S → A → FinDist S) (noise : S → FinDist E) : Prop :=
  ∀ s e a t z, (joint s e a).pmf (t, z) = (row s a).pmf t * (noise t).pmf z

/-- Exact finite expectation reduction for any next-period state-shock value. -/
theorem expect_of_conditionalIndependence
    (joint : S → E → A → FinDist (S × E)) (row : S → A → FinDist S)
    (noise : S → FinDist E) (hci : ConditionalIndependence joint row noise)
    (next : S → E → ℝ) (s : S) (e : E) (a : A) :
    (joint s e a).expect (fun x => next x.1 x.2) =
      (row s a).expect (fun t => (noise t).expect (next t)) := by
  unfold ConditionalIndependence at hci
  simp only [FinDist.expect, smul_eq_mul, Fintype.sum_prod_type, hci,
    Finset.mul_sum, mul_assoc]

/-- The continuation of an ex post maximum becomes an expectation of the
next state's expected maximum under the conditional-independence premise. -/
theorem continuation_expectedMax_of_conditionalIndependence
    (joint : S → E → A → FinDist (S × E)) (row : S → A → FinDist S)
    (noise : S → FinDist E) (hci : ConditionalIndependence joint row noise)
    (menu : S → Finset A) (available : ∀ t, (menu t).Nonempty)
    (next : S → A → ℝ) (shock : S → E → A → ℝ) (s : S) (e : E) (a : A) :
    (joint s e a).expect (fun x =>
      (menuMax (menu x.1) (available x.1)).eval (fun b => next x.1 b + shock x.1 x.2 b)) =
      (row s a).expect (fun t =>
        (expectedMax (menu t) (available t) (noise t) (shock t)).eval (next t)) := by
  exact expect_of_conditionalIndependence joint row noise hci
    (fun t z => (menuMax (menu t) (available t)).eval (fun b => next t b + shock t z b)) s e a

/-- Current flow plus discounted next maximum admits the reduced finite DDC
recursion. All next values may vary with date; no fixed-point premise is used. -/
theorem choiceValue_of_conditionalIndependence
    (joint : S → E → A → FinDist (S × E)) (row : S → A → FinDist S)
    (noise : S → FinDist E) (hci : ConditionalIndependence joint row noise)
    (menu : S → Finset A) (available : ∀ t, (menu t).Nonempty)
    (next : S → A → ℝ) (shock : S → E → A → ℝ)
    (flow : S → E → A → ℝ) (β : ℝ) (s : S) (e : E) (a : A) :
    flow s e a + β * (joint s e a).expect (fun x =>
      (menuMax (menu x.1) (available x.1)).eval (fun b => next x.1 b + shock x.1 x.2 b)) =
      flow s e a + β * (row s a).expect (fun t =>
        (expectedMax (menu t) (available t) (noise t) (shock t)).eval (next t)) := by
  rw [continuation_expectedMax_of_conditionalIndependence joint row noise hci]

end MathEconLib.Examples.Econometrics.DynamicChoice
