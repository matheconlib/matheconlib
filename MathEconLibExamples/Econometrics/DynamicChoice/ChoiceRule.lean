/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Bellman
import Mathlib.Tactic.Ring

/-!
# Compatible surplus and choice probabilities

A choice law supports its surplus: the expected score change under the original
law is a lower bound for the surplus change. Both logit and deterministic
maximization satisfy this condition.
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.DynamicChoice

/-- A surplus with a compatible law of choices at every score vector. -/
structure ChoiceRule (A : Type*) [Fintype A] where
  /-- Ex ante payoff before observing the current taste shock. -/
  surplus : Surplus A
  /-- Distribution of actions conditional on the score vector. -/
  law : (A → ℝ) → FinDist A
  /-- The chosen distribution is a subgradient of the surplus. -/
  supports : ∀ u v, surplus.eval u + (law u).expect (fun a => v a - u a) ≤ surplus.eval v

variable {A : Type*} [Fintype A]

private theorem logitLaw_exp [Nonempty A] (u : A → ℝ) (a : A) :
    (logitLaw u).pmf a = Real.exp (u a - logSum u) := by
  simp only [logitLaw, FinDist.pmf, Real.exp_sub, logSum,
    Real.exp_log (den_pos u)]

/-- Logit probabilities support the log-sum-exp surplus. -/
theorem logit_supports [Nonempty A] (u v : A → ℝ) :
    logSum u + (logitLaw u).expect (fun a => v a - u a) ≤ logSum v := by
  have hp (a : A) :
      (logitLaw u).pmf a * (v a - u a + (logSum u - logSum v + 1)) ≤
        (logitLaw v).pmf a := by
    rw [logitLaw_exp, logitLaw_exp]
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (v a - u a + logSum u - logSum v))
      (Real.exp_pos (u a - logSum u)).le
    have he : Real.exp (u a - logSum u) *
        Real.exp (v a - u a + logSum u - logSum v) = Real.exp (v a - logSum v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    convert h using 1
    ring
  have hs : (logitLaw u).expect
      (fun a => v a - u a + (logSum u - logSum v + 1)) ≤ 1 := by
    calc
      _ = ∑ a, (logitLaw u).pmf a * (v a - u a + (logSum u - logSum v + 1)) := rfl
      _ ≤ ∑ a, (logitLaw v).pmf a := Finset.sum_le_sum fun a _ => hp a
      _ = 1 := (logitLaw v).sum_one
  change (logitLaw u).expect
    ((fun a => v a - u a) + (fun _ => logSum u - logSum v + 1)) ≤ 1 at hs
  rw [FinDist.expect_add, FinDist.expect_const] at hs
  linarith

/-- Unit-scale logit, with the common surplus location normalized away. -/
def logitRule (A : Type*) [Fintype A] [Nonempty A] : ChoiceRule A where
  surplus := logit A
  law := logitLaw
  supports := logit_supports

/-- Deterministic maximization on a nonempty menu, with a fixed choice of ties. -/
def menuMaxRule (m : Finset A) (hm : m.Nonempty) : ChoiceRule A := by
  classical
  refine { surplus := menuMax m hm
           law := fun u => FinDist.pure (Classical.choose (Finset.exists_mem_eq_sup' hm u))
           supports := ?_ }
  intro u v
  rw [FinDist.expect_pure]
  have hc := Classical.choose_spec (Finset.exists_mem_eq_sup' hm u)
  have hv := Finset.le_sup' v hc.1
  change m.sup' hm u + (v _ - u _) ≤ m.sup' hm v
  linarith only [hc.2, hv]

end MathEconLib.Examples.Econometrics.DynamicChoice
