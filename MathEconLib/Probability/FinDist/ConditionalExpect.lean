/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect

/-!
# Conditional expectations for finite distributions

On an event `e` of positive probability, expectation under the conditional distribution
`d.conditionalOn e` is the event-restricted probability-weighted sum divided by `d.probEvent e`,
the elementary formula `E[f ∣ e] = E[f 1_e] / Pr(e)`. A function that is constant on the
conditioning event has that constant as its conditional expectation. Under the uniform
distribution, a conditional expectation is the average of the function over the event, which
identifies population conditional means of an empirical distribution with sample group averages.

Linearity of conditional expectation is inherited from `FinDist.expect_add` and
`FinDist.expect_smul`, since `d.conditionalOn e` is itself a `FinDist`.

## Main statements

* `FinDist.expect_conditionalOn`: Conditional expectation as an event-restricted sum divided by
  the event probability.
* `FinDist.expect_conditionalOn_congr`: Functions that agree on the event have the same
  conditional expectation.
* `FinDist.expect_conditionalOn_of_forall_mem`: A function constant on the event has that
  constant as its conditional expectation.
* `FinDist.expect_conditionalOn_uniform`: Under the uniform distribution, conditional expectation
  is the average over the event.
* `FinDist.probEvent_uniform`: Under the uniform distribution, an event's probability is its
  cardinality divided by the number of outcomes.

## Tags

probability, finite distributions, conditional expectation, sample mean
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability
namespace FinDist

variable {α : Type*} [Fintype α]
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- **Conditional expectation as a ratio.** On a conditioning event `e` with positive probability,
the expectation under `d.conditionalOn e` is the probability-weighted sum of `f` over `e`, divided
by the probability of `e`. -/
theorem expect_conditionalOn (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < d.probEvent e) (f : α → V) :
    (d.conditionalOn e hpos).expect f =
      (d.probEvent e)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), d x • f x := by
  rw [expect_eq_sum, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmf_eq_coe, conditionalOn_apply, condProb_eq_ite]
  by_cases hx : x ∈ e
  · simp only [hx, hpos, and_self, ↓reduceIte, smul_smul, div_eq_inv_mul]
  · simp only [hx, false_and, ↓reduceIte, zero_smul]

/-- Functions that agree on a positive-probability event have the same conditional expectation
given that event. -/
theorem expect_conditionalOn_congr (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < d.probEvent e) {f g : α → V} (hfg : ∀ x ∈ e, f x = g x) :
    (d.conditionalOn e hpos).expect f = (d.conditionalOn e hpos).expect g := by
  rw [expect_conditionalOn, expect_conditionalOn]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfg x (Finset.mem_filter.mp hx).2]

/-- A function equal to `c` at every point of a positive-probability event has conditional
expectation `c` given that event. -/
theorem expect_conditionalOn_of_forall_mem (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < d.probEvent e) {f : α → V} {c : V} (hf : ∀ x ∈ e, f x = c) :
    (d.conditionalOn e hpos).expect f = c := by
  rw [expect_conditionalOn_congr d e hpos (g := fun _ ↦ c) hf, expect_const]

/-- Under the uniform distribution, an event's probability is the number of its points divided by
the number of outcomes. -/
theorem probEvent_uniform [Nonempty α] (e : Set α) [DecidablePred (· ∈ e)] :
    (uniform : FinDist α).probEvent e =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ) / Fintype.card α := by
  simp [probEvent_eq_sum_filter, uniform_apply, div_eq_mul_inv]

/-- Under the uniform distribution, a conditional expectation given a positive-probability event
is the unweighted average of the function over the points of the event. For a sample stored as a
uniform distribution on observation indices, this identifies a population conditional mean with
the corresponding sample group average. -/
theorem expect_conditionalOn_uniform [Nonempty α] (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < (uniform : FinDist α).probEvent e) (f : α → V) :
    ((uniform : FinDist α).conditionalOn e hpos).expect f =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), f x := by
  have hprob : (uniform : FinDist α).probEvent e =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
    rw [probEvent_uniform, div_eq_mul_inv]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expect_conditionalOn]
  simp_rw [uniform_apply, ← Finset.smul_sum, smul_smul, hprob, mul_inv,
    inv_inv, mul_assoc, mul_inv_cancel₀ hcard, mul_one]

end FinDist
end MathEconLib.Probability
